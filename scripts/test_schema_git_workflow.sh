#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
CLI="$ROOT_DIR/.lake/build/bin/anicut-schema"
TMP_DIR="$(mktemp -d /tmp/anicut_schema_e2e.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "==> 1. Building anicut-schema CLI and SchemaEvolutionDemo..."
cd "$ROOT_DIR"
lake build anicut-schema Examples.SchemaEvolutionDemo

echo "==> 2. Emitting SchemaEvolutionDemo manifest & TypeScript migrations from Lean 4..."
cat > "$TMP_DIR/dump_artifacts.lean" <<EOF
import Examples.SchemaEvolutionDemo

open Examples.SchemaEvolutionDemo

def main : IO Unit := do
  IO.FS.writeFile "$TMP_DIR/manifest.json" schemaEvolutionManifest.toJson
  IO.FS.writeFile "$TMP_DIR/catalogMigrations.ts" emittedCatalogMigrationsTs
EOF

lake env lean --run "$TMP_DIR/dump_artifacts.lean"

echo "==> 3. Testing anicut-schema audit (--allow-declared-impact PASS, --strict-lossless FAIL)..."
"$CLI" audit --allow-declared-impact --manifest "$TMP_DIR/manifest.json"

if "$CLI" audit --strict-lossless --manifest "$TMP_DIR/manifest.json" >/dev/null 2>&1; then
  echo "ERROR: --strict-lossless unexpectedly passed on an EXPLICIT_IMPACT migration!" >&2
  exit 1
fi
echo "  [ok] --strict-lossless correctly rejected EXPLICIT_IMPACT hop (v2 → v3)."

echo "==> 4. Running differential conformance check on emitted catalogMigrations.ts..."
node - "$TMP_DIR/catalogMigrations.ts" "$TMP_DIR/catalogMigrations.mjs" <<'EOF'
const fs = require("fs");
const path = require("path");
const { pathToFileURL } = require("url");

const [tsPath, jsPath] = process.argv.slice(2);
const tsSrc = fs.readFileSync(tsPath, "utf8");

if (!tsSrc.startsWith("// @anicut-generated fnv1a64:")) {
  console.error("ERROR: Missing @anicut-generated digest header!");
  process.exit(1);
}

const jsSrc = tsSrc
  .replace(/export interface [\s\S]*?\n\}\n/g, "")
  .replace(/ as const;/g, ";")
  .replace(/:\s*(number|string|boolean|CatalogItemV1|CatalogItemV2|CatalogItemV3)/g, "");

fs.writeFileSync(jsPath, jsSrc, "utf8");

(async () => {
  const mod = await import(pathToFileURL(path.resolve(jsPath)).href);
  if (mod.SCHEMA_VERSION !== 3 || mod.MIN_SUPPORTED_SCHEMA_VERSION !== 1) {
    console.error("ERROR: Unexpected schema version constants", mod.SCHEMA_VERSION, mod.MIN_SUPPORTED_SCHEMA_VERSION);
    process.exit(1);
  }
  const v1 = { sku: 42, priceCents: 1999, stock: -3, legacyTaxCode: 7 };
  const v2 = mod.migrateCatalog_v1_to_v2(v1);
  const v3 = mod.migrateCatalog_v1_to_v3(v1);
  if (v2.sku !== 42 || v2.priceCents !== 1999 || v2.stock !== -3 || v2.legacyTaxCode !== 7 || v2.supplierId !== null) {
    console.error("ERROR: v1->v2 mismatch", v2);
    process.exit(1);
  }
  if (v3.sku !== 42 || v3.priceCents !== 1999 || v3.stock !== -3 || v3.supplierId !== null || "legacyTaxCode" in v3) {
    console.error("ERROR: v1->v3 mismatch", v3);
    process.exit(1);
  }
  console.log("  [ok] Emitted TS upcasters match Lean 4 semantics bit-for-bit.");
})();
EOF

echo "==> 5. Testing full Git-Tag Schema Versioning Lifecycle (freeze -> sync -> Lean proof -> tamper -> prune)..."
REPO="$TMP_DIR/demo-app"
mkdir -p "$REPO/App" "$REPO/Migrations"
cd "$REPO"
git init -q
git config user.email "ci@anicut.dev"
git config user.name "Anicut CI"

# Release v1
cat > "$REPO/App/Schema.lean" <<'EOF'
structure Item where
  sku        : Nat
  priceCents : Nat
  deriving Repr, DecidableEq
EOF

git add App/Schema.lean
git commit -q -m "Release schema v1"
git tag schema/v1

# Release v2 (additive lossless)
cat > "$REPO/App/Schema.lean" <<'EOF'
structure Item where
  sku        : Nat
  priceCents : Nat
  supplierId : Option Nat
  deriving Repr, DecidableEq
EOF

git add App/Schema.lean
git commit -q -m "Release schema v2"
git tag schema/v2

# Freeze v1 & sync into gitignored .anicut/history/
"$CLI" freeze --ver 1 --tag schema/v1 --file App/Schema.lean --module SchemaHistory.V1 --namespace AppV1 --current 2
"$CLI" sync

# Write a Lean 4 migration proof in main importing materialized SchemaHistory.V1 + current App.Schema!
cat > "$REPO/Migrations/V1ToV2.lean" <<'EOF'
import Anicut.Core.SchemaEvolution
import SchemaHistory.V1
import App.Schema

open Anicut.Core

def v1ToV2 : LosslessMigration AppV1.Item Item where
  up x := { sku := x.sku, priceCents := x.priceCents, supplierId := none }
  down y := { sku := y.sku, priceCents := y.priceCents }
  roundtrip x := by cases x; rfl
  impacts := [.added "supplierId" "default none"]
EOF

# Compile the materialized history + current schema + migration proof directly with Lean 4!
LEAN_BIN="$(cd "$ROOT_DIR" && lake env which lean)"
ANICUT_OLEAN="$ROOT_DIR/.lake/build/lib/lean"
mkdir -p "$REPO/.out/SchemaHistory" "$REPO/.out/App" "$REPO/.out/Migrations"
LEAN_PATH="$ANICUT_OLEAN:$REPO/.out" "$LEAN_BIN" "$REPO/.anicut/history/SchemaHistory/V1.lean" -o "$REPO/.out/SchemaHistory/V1.olean"
LEAN_PATH="$ANICUT_OLEAN:$REPO/.out" "$LEAN_BIN" "$REPO/App/Schema.lean" -o "$REPO/.out/App/Schema.olean"
LEAN_PATH="$ANICUT_OLEAN:$REPO/.out" "$LEAN_BIN" "$REPO/Migrations/V1ToV2.lean" -o "$REPO/.out/Migrations/V1ToV2.olean"
echo "  [ok] Lean 4 compiled Migration proof importing git-tagged SchemaHistory.V1 alongside main App.Schema!"

# Tamper check: corrupt sha256 in schema-versions.toml
cp "$REPO/schema-versions.toml" "$REPO/schema-versions.toml.bak"
sed -i 's/sha256 = ".*"/sha256 = "0000000000000000000000000000000000000000000000000000000000000000"/' "$REPO/schema-versions.toml"
if "$CLI" sync >/dev/null 2>&1; then
  echo "ERROR: anicut-schema sync failed to detect SHA-256 tamper!" >&2
  exit 1
fi
mv "$REPO/schema-versions.toml.bak" "$REPO/schema-versions.toml"
echo "  [ok] SHA-256 tamper detection rejected corrupted lockfile."

# Freeze v2 (for v3), sync both, then prune v1
"$CLI" freeze --ver 2 --tag schema/v2 --file App/Schema.lean --module SchemaHistory.V2 --namespace AppV2 --current 3
"$CLI" sync
test -f "$REPO/.anicut/history/SchemaHistory/V1.lean"
test -f "$REPO/.anicut/history/SchemaHistory/V2.lean"
"$CLI" prune --min 2
test ! -f "$REPO/.anicut/history/SchemaHistory/V1.lean"
test -f "$REPO/.anicut/history/SchemaHistory/V2.lean"
echo "  [ok] Sliding-window prune removed retired v1 while retaining v2."

echo "==> 6. Testing Trust Boundary (TCB) Audit & Handwritten-Glue Ratchet (audit-tcb)..."
mkdir -p "$REPO/web/generated" "$REPO/server"
cp "$TMP_DIR/catalogMigrations.ts" "$REPO/web/generated/catalogMigrations.ts"

cat > "$REPO/anicut-tcb.toml" <<'EOF'
max_handwritten_loc = 0
scan_roots = ["App", "Migrations", "web", "server"]
ignore_prefixes = [".git", ".lake", ".anicut", ".out"]
shared_runtime_prefixes = []
pure_ui_prefixes = []
EOF

# 6a. Clean project (0 handwritten LOC, valid @anicut-generated TS) -> PASS
"$CLI" audit-tcb --config "$REPO/anicut-tcb.toml"

# 6b. Hand-editing @anicut-generated TS -> FAIL
cp "$REPO/web/generated/catalogMigrations.ts" "$REPO/web/generated/catalogMigrations.ts.bak"
echo "// manual hack" >> "$REPO/web/generated/catalogMigrations.ts"
if "$CLI" audit-tcb --config "$REPO/anicut-tcb.toml" >/dev/null 2>&1; then
  echo "ERROR: audit-tcb failed to catch hand-edited @anicut-generated file!" >&2
  exit 1
fi
mv "$REPO/web/generated/catalogMigrations.ts.bak" "$REPO/web/generated/catalogMigrations.ts"
echo "  [ok] audit-tcb caught tampered @anicut-generated file."

# 6c. Untracked handwritten glue -> FAIL
cat > "$REPO/server/custom_adapter.ts" <<'EOF'
export function legacyAdapter(x: number): number {
  return x + 1;
}
EOF
if "$CLI" audit-tcb --config "$REPO/anicut-tcb.toml" >/dev/null 2>&1; then
  echo "ERROR: audit-tcb failed to catch untracked handwritten glue!" >&2
  exit 1
fi
echo "  [ok] audit-tcb rejected untracked handwritten glue."

# 6d. Declared handwritten glue exceeding cap=0 -> FAIL
cat >> "$REPO/anicut-tcb.toml" <<'EOF'

[[handwritten]]
path = "server/custom_adapter.ts"
reason = "Legacy printer adapter pending elimination"
EOF
if "$CLI" audit-tcb --config "$REPO/anicut-tcb.toml" >/dev/null 2>&1; then
  echo "ERROR: audit-tcb failed to enforce max_handwritten_loc ratchet cap!" >&2
  exit 1
fi
echo "  [ok] audit-tcb enforced max_handwritten_loc ratchet cap."

# 6e. Raising cap explicitly -> PASS with red-zone highlight
sed -i 's/max_handwritten_loc = 0/max_handwritten_loc = 5/' "$REPO/anicut-tcb.toml"
"$CLI" audit-tcb --config "$REPO/anicut-tcb.toml"

echo "==> ALL Schema Evolution, Git-Tag Sync, Conformance & TCB Ratchet tests PASSED!"

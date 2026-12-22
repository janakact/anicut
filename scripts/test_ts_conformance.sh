#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
TS_FILE="$ROOT_DIR/clients/offline-pos-app/src/generated/posKernel.ts"
VEC_FILE="/tmp/anicut_pos_vectors.json"
JS_TMP="/tmp/anicut_pos_kernel.mjs"

echo "==> 1. Generating TypeScript kernel & Lean 4 golden vectors..."
mkdir -p "$(dirname "$TS_FILE")"
lake exe anicut-emit ts "$TS_FILE"
lake exe anicut-emit vectors "$VEC_FILE"

echo "==> 2. Running differential Lean 4 vs. generated TypeScript conformance check..."
node - "$TS_FILE" "$VEC_FILE" "$JS_TMP" <<'EOF'
const fs = require("fs");
const path = require("path");
const { pathToFileURL } = require("url");

const [tsPath, vecPath, jsTmp] = process.argv.slice(2);
const tsSrc = fs.readFileSync(tsPath, "utf8");

// Strip type-only annotations cleanly for dependency-free Node execution
const jsSrc = tsSrc
  .replace(/export interface [\s\S]*?\n\}\n/g, "")
  .replace(/:\s*readonly\s*\([^)]+\)\[\]/g, "")
  .replace(/:\s*(number|string|boolean|LineItem|StockDelta)/g, "");

fs.writeFileSync(jsTmp, jsSrc, "utf8");

(async () => {
  const mod = await import(pathToFileURL(path.resolve(jsTmp)).href);
  const vectors = JSON.parse(fs.readFileSync(vecPath, "utf8"));
  let passed = 0;

  for (const v of vectors) {
    const actual = {
      cartSubtotal: mod.cartSubtotal(v.items),
      discountCents: mod.discountCents(mod.cartSubtotal(v.items), v.discountPct),
      grandTotalCents: mod.grandTotalCents(v.items, v.discountPct, v.taxPct),
      canAuthorizeDiscount: mod.canAuthorizeDiscount(v.role, v.discountPct),
      canAuthorizeRefund: mod.canAuthorizeRefund(v.role),
      rebasedStock: mod.rebaseSkuStock(v.serverStock, v.sku, v.pending),
    };

    for (const [k, exp] of Object.entries(v.expected)) {
      if (actual[k] !== exp) {
        console.error(`MISMATCH in vector '${v.label}' field '${k}': Lean=${exp}, TS=${actual[k]}`);
        process.exit(1);
      }
    }
    passed += 1;
  }

  console.log(`==> Conformance PASSED: ${passed}/${vectors.length} golden vectors match Lean 4 bit-for-bit.`);
})();
EOF

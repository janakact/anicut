import Anicut.Compile.TsEmit
import Anicut.Compile.Json
import Examples.OfflinePosSync

/-!
# Shared Client Kernel Emitter & Conformance Vector Generator (`EmitClient.lean`)

CLI executable (`lake exe anicut-emit`):
1. Emits strict zero-dependency TypeScript (`posKernel.ts`) directly from `posKernelModule`.
2. Evaluates a comprehensive golden vector suite directly inside the Lean 4 runtime and prints
   JSON expected results so `scripts/test_ts_conformance.sh` can assert 100% bit-for-bit parity
   between Lean 4 and the generated TypeScript module.
-/

open Anicut.Compile
open Examples.OfflinePosSync

private def goldenVectorsJson : String :=
  let cases : List (String × List LineItem × Nat × Nat × Role × Int × Nat × List (Nat × Int)) := [
    ("basic_cashier_10pct",
      [{ sku := 1, qty := 2, unitPriceCents := 1250 }],
      10, 8, .cashier, 20, 1, [(1, -2), (1, -3)]),
    ("multi_item_rounding",
      [{ sku := 1, qty := 3, unitPriceCents := 333 }, { sku := 2, qty := 7, unitPriceCents := 199 }],
      15, 7, .cashier, 10, 1, [(1, -12), (2, -5), (1, 4)]),
    ("manager_100pct_free",
      [{ sku := 3, qty := 4, unitPriceCents := 999 }],
      100, 18, .manager, 5, 3, [(3, -4)]),
    ("over_100pct_clamped",
      [{ sku := 1, qty := 5, unitPriceCents := 250 }],
      150, 10, .manager, 20, 1, [(1, -25)]),
    ("cashier_over_15pct_denied",
      [{ sku := 2, qty := 1, unitPriceCents := 5000 }],
      20, 5, .cashier, 0, 2, []),
    ("empty_cart_zero",
      [],
      15, 12, .cashier, 12, 1, [(2, -1)]),
    ("zero_tax_odd_cents",
      [{ sku := 4, qty := 9, unitPriceCents := 17 }],
      7, 0, .cashier, 3, 4, [(4, -10), (4, 2)])
  ]
  let rows := cases.map fun (label, items, disc, tax, role, srvStock, sku, pending) =>
    let roleStr := match role with | .manager => "manager" | .cashier => "cashier"
    let rebased := pending.foldl (fun acc op => if op.1 = sku then acc + op.2 else acc) srvStock
    jsonObj [
      ("label", jsonStr label),
      ("items", jsonArr (items.map fun it =>
        jsonObj [("sku", jsonNat it.sku), ("qty", jsonNat it.qty), ("unitPriceCents", jsonNat it.unitPriceCents)])),
      ("discountPct", jsonNat disc),
      ("taxPct", jsonNat tax),
      ("role", jsonStr roleStr),
      ("serverStock", jsonInt srvStock),
      ("sku", jsonNat sku),
      ("pending", jsonArr (pending.map fun (k, d) =>
        jsonObj [("sku", jsonNat k), ("delta", jsonInt d)])),
      ("expected", jsonObj [
        ("cartSubtotal", jsonNat (cartSubtotal items)),
        ("discountCents", jsonNat (discountCents (cartSubtotal items) disc)),
        ("grandTotalCents", jsonNat (grandTotalCents items disc tax)),
        ("canAuthorizeDiscount", jsonBool (canAuthorizeDiscount role disc)),
        ("canAuthorizeRefund", jsonBool (canAuthorizeRefund role)),
        ("rebasedStock", jsonInt rebased)
      ])
    ]
  jsonArr rows

def main (args : List String) : IO Unit := do
  match args with
  | ["ts", outPath] =>
    let code := emitTsModule posKernelModule
    IO.FS.writeFile outPath code
    IO.println s!"Emitted TypeScript kernel to {outPath} ({code.length} bytes)"
  | ["vectors", outPath] =>
    let vecs := goldenVectorsJson
    IO.FS.writeFile outPath vecs
    IO.println s!"Wrote Lean conformance vectors to {outPath}"
  | _ =>
    IO.println (emitTsModule posKernelModule)

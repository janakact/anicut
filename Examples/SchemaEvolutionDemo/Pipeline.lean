import Examples.SchemaEvolutionDemo.Spec
import Anicut.Compile.KernelIR

/-!
# Formally Verified Schema Evolution Reference Example — Implementation (`Pipeline.lean`)

Implements:
- `catalogMachineV1`, `catalogMachineV2`, `catalogMachineV3`
- Forward/backward schema transforms (`upV1ToV2`, `downV2ToV1`, `upV2ToV3`)
- Command upcasters (`upcastCmdV1ToV2`, `upcastCmdV2ToV3`)
- Per-version `VerifiedCodec`s (`codecV1`, `codecV2`, `codecV3Item`) over `List Int`
- Mixed-version `ProtocolAdapter` (`catalogAdapterV3`)
- Shared `KModule` (`catalogMigrationKernelModule`) for zero-drift TypeScript upcaster emission
-/

namespace Examples.SchemaEvolutionDemo

open Anicut.Core
open Anicut.Distributed
open Anicut.Compile

/-! ### Stateful Machines (`v1`, `v2`, `v3`) -/

def catalogMachineV1 : Machine CmdV1 OutEvent where
  State := CatalogItemV1
  init  := { sku := 1, priceCents := 1000, stock := 0, legacyTaxCode := 0 }
  step  := fun s cmd =>
    match cmd with
    | .adjustStock delta =>
      let s' := { s with stock := s.stock + delta }
      (s', [.stockChanged s.sku s'.stock])
    | .setPrice p =>
      let s' := { s with priceCents := p }
      (s', [.priceChanged s.sku p])

def catalogMachineV2 : Machine CmdV2 OutEvent where
  State := CatalogItemV2
  init  := { sku := 1, priceCents := 1000, stock := 0, legacyTaxCode := 0, supplierId := none }
  step  := fun s cmd =>
    match cmd with
    | .adjustStock delta =>
      let s' := { s with stock := s.stock + delta }
      (s', [.stockChanged s.sku s'.stock])
    | .setPrice p =>
      let s' := { s with priceCents := p }
      (s', [.priceChanged s.sku p])
    | .setSupplier sup =>
      let s' := { s with supplierId := sup }
      (s', [.supplierChanged s.sku sup])

def catalogMachineV3 : Machine CmdV3 OutEvent where
  State := CatalogItemV3
  init  := { sku := 1, priceCents := 1000, stock := 0, supplierId := none }
  step  := fun s cmd =>
    match cmd with
    | .adjustStock delta =>
      let s' := { s with stock := s.stock + delta }
      (s', [.stockChanged s.sku s'.stock])
    | .setPrice p =>
      let s' := { s with priceCents := p }
      (s', [.priceChanged s.sku p])
    | .setSupplier sup =>
      let s' := { s with supplierId := sup }
      (s', [.supplierChanged s.sku sup])

/-! ### Schema Migrations & Command Upcasters -/

/-- Additive lossless upgrade `v1 → v2`: introduces `supplierId := none`. -/
def upV1ToV2 (x : CatalogItemV1) : CatalogItemV2 :=
  { sku := x.sku, priceCents := x.priceCents, stock := x.stock,
    legacyTaxCode := x.legacyTaxCode, supplierId := none }

def downV2ToV1 (x : CatalogItemV2) : CatalogItemV1 :=
  { sku := x.sku, priceCents := x.priceCents, stock := x.stock,
    legacyTaxCode := x.legacyTaxCode }

/-- Audited lossy upgrade `v2 → v3`: explicitly drops deprecated `legacyTaxCode`. -/
def upV2ToV3 (x : CatalogItemV2) : CatalogItemV3 :=
  { sku := x.sku, priceCents := x.priceCents, stock := x.stock,
    supplierId := x.supplierId }

def projectV2Kept (x : CatalogItemV2) : KeptCatalogItem :=
  { sku := x.sku, priceCents := x.priceCents, stock := x.stock, supplierId := x.supplierId }

def projectV3Kept (x : CatalogItemV3) : KeptCatalogItem :=
  { sku := x.sku, priceCents := x.priceCents, stock := x.stock, supplierId := x.supplierId }

def upcastCmdV1ToV2 : CmdV1 → CmdV2
  | .adjustStock d => .adjustStock d
  | .setPrice p    => .setPrice p

def upcastCmdV2ToV3 : CmdV2 → CmdV3
  | .adjustStock d   => .adjustStock d
  | .setPrice p      => .setPrice p
  | .setSupplier sup => .setSupplier sup

/-! ### Per-Version Lossless Wire Codecs (`List Int`) -/

def encodeOptNat : Option Nat → List Int
  | none   => [0, 0]
  | some n => [1, Int.ofNat n]

def decodeOptNat (tag val : Int) : Option (Option Nat) :=
  if tag == 0 then some none
  else if tag == 1 then
    if val ≥ 0 then some (some val.toNat) else none
  else none

def codecV1 : VerifiedCodec CatalogItemV1 (List Int) where
  encode x := [Int.ofNat x.sku, Int.ofNat x.priceCents, x.stock, Int.ofNat x.legacyTaxCode]
  decode
    | [s, p, st, t] =>
      if s ≥ 0 && p ≥ 0 && t ≥ 0 then
        some { sku := s.toNat, priceCents := p.toNat, stock := st, legacyTaxCode := t.toNat }
      else none
    | _ => none
  roundtrip x := by
    cases x
    simp

def codecV2 : VerifiedCodec CatalogItemV2 (List Int) where
  encode x :=
    [Int.ofNat x.sku, Int.ofNat x.priceCents, x.stock, Int.ofNat x.legacyTaxCode] ++
    encodeOptNat x.supplierId
  decode
    | [s, p, st, t, tag, sup] =>
      if s ≥ 0 && p ≥ 0 && t ≥ 0 then
        match decodeOptNat tag sup with
        | some supOpt =>
          some { sku := s.toNat, priceCents := p.toNat, stock := st,
                 legacyTaxCode := t.toNat, supplierId := supOpt }
        | none => none
      else none
    | _ => none
  roundtrip x := by
    cases x with
    | mk sku price stock tax sup =>
      cases sup <;> simp [encodeOptNat, decodeOptNat]

def codecV3Item : VerifiedCodec CatalogItemV3 (List Int) where
  encode x :=
    [Int.ofNat x.sku, Int.ofNat x.priceCents, x.stock] ++ encodeOptNat x.supplierId
  decode
    | [s, p, st, tag, sup] =>
      if s ≥ 0 && p ≥ 0 then
        match decodeOptNat tag sup with
        | some supOpt =>
          some { sku := s.toNat, priceCents := p.toNat, stock := st, supplierId := supOpt }
        | none => none
      else none
    | _ => none
  roundtrip x := by
    cases x with
    | mk sku price stock sup =>
      cases sup <;> simp [encodeOptNat, decodeOptNat]

/-! ### Mixed-Version Protocol Adapter (`v1..v3` → `CmdV3`) -/

def catalogAdapterV3 : ProtocolAdapter WireCmd CmdV3 where
  minVer    := 1
  serverVer := 3
  hRange    := by decide
  decodeAndUpcast ver wire :=
    match ver, wire with
    | 1, .v1 c => some (upcastCmdV2ToV3 (upcastCmdV1ToV2 c))
    | 2, .v2 c => some (upcastCmdV2ToV3 c)
    | 3, .v3 c => some c
    | _, _     => none

/-! ### Shared Pure Kernel IR (`KModule`) for TypeScript Upcaster Emission -/

def catalogMigrationKernelModule : KModule where
  name := "catalogMigrations"
  doc  := "Formally verified schema migration & event upcaster module emitted from Lean 4."
  types := [
    .structDecl "CatalogItemV1" [
      ("sku", .nat), ("priceCents", .nat), ("stock", .int), ("legacyTaxCode", .nat)
    ] "Schema v1 catalog item",
    .structDecl "CatalogItemV2" [
      ("sku", .nat), ("priceCents", .nat), ("stock", .int),
      ("legacyTaxCode", .nat), ("supplierId", .option .nat)
    ] "Schema v2 catalog item (additive lossless)",
    .structDecl "CatalogItemV3" [
      ("sku", .nat), ("priceCents", .nat), ("stock", .int), ("supplierId", .option .nat)
    ] "Schema v3 catalog item (audited drop of legacyTaxCode)"
  ]
  functions := [
    {
      name    := "migrateCatalog_v1_to_v2"
      params  := [("x", .named "CatalogItemV1")]
      retType := .named "CatalogItemV2"
      doc     := "Proved LOSSLESS upgrade v1 → v2 (adds supplierId = null)."
      body    := .mkStruct "CatalogItemV2" [
        ("sku", .field (.var "x") "sku"),
        ("priceCents", .field (.var "x") "priceCents"),
        ("stock", .field (.var "x") "stock"),
        ("legacyTaxCode", .field (.var "x") "legacyTaxCode"),
        ("supplierId", .litNone)
      ]
    },
    {
      name    := "migrateCatalog_v2_to_v3"
      params  := [("x", .named "CatalogItemV2")]
      retType := .named "CatalogItemV3"
      doc     := "Proved AUDITED upgrade v2 → v3 (explicitly drops legacyTaxCode, preserves all other fields)."
      body    := .mkStruct "CatalogItemV3" [
        ("sku", .field (.var "x") "sku"),
        ("priceCents", .field (.var "x") "priceCents"),
        ("stock", .field (.var "x") "stock"),
        ("supplierId", .field (.var "x") "supplierId")
      ]
    },
    {
      name    := "migrateCatalog_v1_to_v3"
      params  := [("x", .named "CatalogItemV1")]
      retType := .named "CatalogItemV3"
      doc     := "Composed multi-hop upgrade v1 → v2 → v3."
      body    := .call "migrateCatalog_v2_to_v3" [.call "migrateCatalog_v1_to_v2" [.var "x"]]
    }
  ]

end Examples.SchemaEvolutionDemo

/-!
# Zero-Dependency JSON Codec (`Anicut/Compile/Json.lean`)

Reusable JSON encoder and recursive-descent parser with zero external Lean dependencies.
Supports nested objects, arrays, signed integers, booleans, strings, and null, enabling
nested command payloads (`LineItem`, `EventEnvelope`, batch sync requests) across
`Manifest.lean` and compiled Rust FFI pipelines.
-/

namespace Anicut.Compile

/-- Escape a string for safe JSON emission. -/
def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c) ""

def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

def jsonInt (n : Int) : String :=
  toString n

def jsonNat (n : Nat) : String :=
  toString n

def jsonArr (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

def jsonObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (k, v) => jsonStr k ++ ":" ++ v) ++ "}"

/-- Dynamically typed JSON AST for nested payload decoding & encoding. -/
inductive JsonVal where
  | null
  | bool (b : Bool)
  | int  (n : Int)
  | str  (s : String)
  | arr  (items : List JsonVal)
  | obj  (fields : List (String × JsonVal))
  deriving Repr, BEq

mutual
  def JsonVal.render : JsonVal → String
    | .null     => "null"
    | .bool b   => jsonBool b
    | .int n    => jsonInt n
    | .str s    => jsonStr s
    | .arr xs   => "[" ++ String.intercalate "," (renderList xs) ++ "]"
    | .obj kvs  => "{" ++ String.intercalate "," (renderFields kvs) ++ "}"

  def renderList : List JsonVal → List String
    | [] => []
    | x :: xs => x.render :: renderList xs

  def renderFields : List (String × JsonVal) → List String
    | [] => []
    | (k, v) :: rest => (jsonStr k ++ ":" ++ v.render) :: renderFields rest
end

namespace JsonVal

def getField? : JsonVal → String → Option JsonVal
  | .obj kvs, key =>
    match kvs.find? (fun p => p.1 == key) with
    | some (_, v) => some v
    | none => none
  | _, _ => none

def asStr? : JsonVal → Option String
  | .str s => some s
  | _ => none

def asInt? : JsonVal → Option Int
  | .int n => some n
  | _ => none

def asNat? : JsonVal → Option Nat
  | .int n => if n ≥ 0 then some n.toNat else none
  | _ => none

def asBool? : JsonVal → Option Bool
  | .bool b => some b
  | _ => none

def asArr? : JsonVal → Option (List JsonVal)
  | .arr xs => some xs
  | _ => none

def getStr (j : JsonVal) (key : String) : Except String String :=
  match j.getField? key >>= asStr? with
  | some s => .ok s
  | none => .error s!"Missing or invalid string field `{key}`"

def getInt (j : JsonVal) (key : String) : Except String Int :=
  match j.getField? key >>= asInt? with
  | some n => .ok n
  | none => .error s!"Missing or invalid int field `{key}`"

def getNat (j : JsonVal) (key : String) : Except String Nat :=
  match j.getField? key >>= asNat? with
  | some n => .ok n
  | none => .error s!"Missing or invalid nat field `{key}`"

def getBool (j : JsonVal) (key : String) : Except String Bool :=
  match j.getField? key >>= asBool? with
  | some b => .ok b
  | none => .error s!"Missing or invalid bool field `{key}`"

def getArr (j : JsonVal) (key : String) : Except String (List JsonVal) :=
  match j.getField? key >>= asArr? with
  | some xs => .ok xs
  | none => .error s!"Missing or invalid array field `{key}`"

def getObj (j : JsonVal) (key : String) : Except String JsonVal :=
  match j.getField? key with
  | some (.obj kvs) => .ok (.obj kvs)
  | _ => .error s!"Missing or invalid object field `{key}`"

def getStrD (j : JsonVal) (key : String) (default : String) : String :=
  (j.getField? key >>= asStr?).getD default

def getIntD (j : JsonVal) (key : String) (default : Int) : Int :=
  (j.getField? key >>= asInt?).getD default

def getNatD (j : JsonVal) (key : String) (default : Nat) : Nat :=
  (j.getField? key >>= asNat?).getD default

def getBoolD (j : JsonVal) (key : String) (default : Bool) : Bool :=
  (j.getField? key >>= asBool?).getD default

end JsonVal

/-! ### Total Fuel-Bounded Recursive-Descent JSON Parser -/

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then skipWs cs else c :: cs

private def parseStringChars : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "Unterminated JSON string"
  | '"' :: rest, acc => .ok (String.ofList acc.reverse, rest)
  | '\\' :: c :: rest, acc =>
    let decoded := match c with
      | '"'  => '"'
      | '\\' => '\\'
      | '/'  => '/'
      | 'n'  => '\n'
      | 'r'  => '\r'
      | 't'  => '\t'
      | _    => c
    parseStringChars rest (decoded :: acc)
  | '\\' :: [], _ => .error "Trailing escape in JSON string"
  | c :: rest, acc => parseStringChars rest (c :: acc)

private def takeDigits : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc =>
    if c.isDigit then takeDigits rest (c :: acc)
    else (acc.reverse, c :: rest)

private def parseDigitsNat (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private def parseNumberChars (cs : List Char) : Except String (Int × List Char) :=
  let (neg, rest0) := match cs with
    | '-' :: r => (true, r)
    | _ => (false, cs)
  let (ds, rest1) := takeDigits rest0 []
  if ds.isEmpty then
    .error "Invalid JSON number"
  else
    -- Skip optional fractional/exponent digits if present (truncating to integer)
    let rest2 := match rest1 with
      | '.' :: r => (takeDigits r []).2
      | _ => rest1
    let n : Int := Int.ofNat (parseDigitsNat ds)
    .ok (if neg then -n else n, rest2)

private def parseValAux : Nat → List Char → Except String (JsonVal × List Char)
  | 0, _ => .error "JSON nesting or length limit exceeded"
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => .error "Unexpected end of JSON input"
    | '"' :: rest => do
      let (s, rem) ← parseStringChars rest []
      .ok (.str s, rem)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, rest)
    | '[' :: rest => parseArrAux fuel (skipWs rest) []
    | '{' :: rest => parseObjAux fuel (skipWs rest) []
    | c :: rest =>
      if c == '-' || c.isDigit then do
        let (n, rem) ← parseNumberChars (c :: rest)
        .ok (.int n, rem)
      else
        .error s!"Unexpected JSON character `{c}`"
where
  parseArrAux : Nat → List Char → List JsonVal → Except String (JsonVal × List Char)
    | 0, _, _ => .error "JSON array length limit exceeded"
    | _, ']' :: rest, acc => .ok (.arr acc.reverse, rest)
    | fuel + 1, cs, acc => do
      let (v, rem0) ← parseValAux fuel cs
      match skipWs rem0 with
      | ',' :: rem1 => parseArrAux fuel (skipWs rem1) (v :: acc)
      | ']' :: rem1 => .ok (.arr (v :: acc).reverse, rem1)
      | _ => .error "Expected `,` or `]` in JSON array"

  parseObjAux : Nat → List Char → List (String × JsonVal) → Except String (JsonVal × List Char)
    | 0, _, _ => .error "JSON object length limit exceeded"
    | _, '}' :: rest, acc => .ok (.obj acc.reverse, rest)
    | fuel + 1, '"' :: rest, acc => do
      let (key, rem0) ← parseStringChars rest []
      match skipWs rem0 with
      | ':' :: rem1 =>
        let (v, rem2) ← parseValAux fuel (skipWs rem1)
        match skipWs rem2 with
        | ',' :: rem3 => parseObjAux fuel (skipWs rem3) ((key, v) :: acc)
        | '}' :: rem3 => .ok (.obj ((key, v) :: acc).reverse, rem3)
        | _ => .error "Expected `,` or `}` in JSON object"
      | _ => .error "Expected `:` after JSON object key"
    | _, _, _ => .error "Expected string key or `}` in JSON object"

/-- Parse a JSON string into a `JsonVal` AST. -/
def parseJson (s : String) : Except String JsonVal := do
  let cs := s.toList
  let fuel := cs.length * 4 + 64
  let (v, rem) ← parseValAux fuel cs
  if (skipWs rem).isEmpty then
    .ok v
  else
    .error "Trailing characters after JSON value"

end Anicut.Compile

module

public import Ecma262.Runtime.Errors

@[expose] public section

namespace Ecma262.Runtime.URI

abbrev Octet := Fin 256
abbrev Scalar := {p : CodePoint // p.val < 0xD800 ∨ 0xE000 ≤ p.val}

def scalar? (n : Nat) : Option Scalar :=
  if h : n < 0x110000 ∧ (n < 0xD800 ∨ 0xE000 ≤ n) then
    some ⟨⟨n,h.1⟩,h.2⟩
  else none

theorem scalar_self (p : Scalar) : scalar? p.val.val = some p := by
  simp [scalar?,p.val.isLt,p.property]

def continuation (n : Nat) : Octet := ⟨128 + n % 64,by omega⟩

/-- Shortest-form UTF-8. Surrogate code points are outside the domain. -/
def utf8 (p : Scalar) : List Octet :=
  let n := p.val.val
  if h : n < 128 then [⟨n,by omega⟩]
  else if h : n < 2048 then [⟨192 + n / 64,by omega⟩,continuation n]
  else if h : n < 65536 then
    [⟨224 + n / 4096,by omega⟩,continuation (n / 64),continuation n]
  else
    [⟨240 + n / 262144,by omega⟩,continuation (n / 4096),continuation (n / 64),continuation n]

def payload : List Octet → Option Nat
  | [a] => some a.val
  | [a,b] => some ((a.val % 32) * 64 + b.val % 64)
  | [a,b,c] => some ((a.val % 16) * 4096 + (b.val % 64) * 64 + c.val % 64)
  | [a,b,c,d] =>
    some ((a.val % 8) * 262144 + (b.val % 64) * 4096 + (c.val % 64) * 64 + d.val % 64)
  | _ => none

/-- Require that every bit agrees with the canonical encoding. This checks
continuation markers, sequence length, overlong forms and the scalar range. -/
def decodeUTF8 (xs : List Octet) : Option Scalar := do
  let p ← scalar? (← payload xs)
  if utf8 p = xs then some p else none

theorem payload_utf8 (p : Scalar) : payload (utf8 p) = some p.val.val := by
  unfold utf8
  dsimp only
  split
  · rfl
  · split
    · simp only [payload,continuation,Option.some.injEq]
      omega
    · split <;> simp only [payload,continuation,Option.some.injEq] <;> omega

theorem decodeUTF8_iff (xs : List Octet) (p : Scalar) :
    decodeUTF8 xs = some p ↔ xs = utf8 p := by
  constructor
  · intro h
    unfold decodeUTF8 at h
    cases hp : payload xs with
    | none => simp [hp] at h
    | some n =>
      cases hs : scalar? n with
      | none => simp [hp,hs] at h
      | some q =>
        by_cases he : utf8 q = xs
        · simp [hp,hs,he] at h
          subst p
          exact he.symm
        · simp [hp,hs,he] at h
  · rintro rfl
    simp [decodeUTF8,payload_utf8,scalar_self]

abbrev Nibble := Fin 16

def hexDigit (n : Nibble) : Unit16 :=
  ⟨if n.val < 10 then 48 + n.val else 55 + n.val,by split <;> omega⟩

def escape (b : Octet) : Units :=
  [37,hexDigit ⟨b.val / 16,by omega⟩,hexDigit ⟨b.val % 16,by omega⟩]

theorem hexDigit_inverse (n : Nibble) :
    NumericText.digitValue (hexDigit n).val = n.val := by
  simp only [hexDigit,NumericText.digitValue]
  split <;> (repeat' split) <;> omega

theorem hexDigit_grammar (u : Unit16) :
    NumericText.digitValue u.val < 16 ↔
      (48 ≤ u.val ∧ u.val ≤ 57) ∨ (65 ≤ u.val ∧ u.val ≤ 70) ∨ (97 ≤ u.val ∧ u.val ≤ 102) := by
  unfold NumericText.digitValue
  (repeat' split) <;> omega

def hexPair (a b : Unit16) : Option Octet :=
  let x := NumericText.digitValue a.val
  let y := NumericText.digitValue b.val
  if h : x < 16 ∧ y < 16 then some ⟨16*x+y,by omega⟩ else none

theorem hexPair_inverse (n : Octet) :
    hexPair (hexDigit ⟨n.val / 16,by omega⟩) (hexDigit ⟨n.val % 16,by omega⟩) = some n := by
  simp only [hexPair,hexDigit_inverse]
  split
  · simp only [Option.some.injEq,Fin.ext_iff]
    omega
  · omega

abbrev SyntaxErrors := {xs : List ObjectId // xs ≠ []}

/-- ParseHexOctet receives the two units of the substring. The grammar
HexDigits[~Sep] accepts exactly two HexDigits here. An invalid pair reports
one SyntaxError object, as permitted by ParseText. -/
def parseHexOctet (r : Realm) (a b : Unit16) : Program (Octet ⊕ SyntaxErrors) := do
  if let some n := hexPair a b then return .inl n
  let err ← alloc (errorCell (r.errorProto (.native .syntaxError)))
  return .inr ⟨[err],by simp⟩

def reserved : JSString := lit ";/?:@&=+$,#"

def alwaysUnescaped (u : Unit16) : Bool :=
  decide (48 ≤ u.val ∧ u.val ≤ 57 ∨ 65 ≤ u.val ∧ u.val ≤ 90 ∨ 97 ≤ u.val ∧ u.val ≤ 122) ||
  [95,45,46,33,126,42,39,40,41].contains u

theorem scalar_isSome (p : CodePoint) :
    (scalar? p.val).isSome = decide (p.val < 55296 ∨ 57344 ≤ p.val) := by
  by_cases h : p.val < 55296 ∨ 57344 ≤ p.val <;> simp [scalar?,p.isLt,h]

theorem readHead_scalar (u : Unit16) (rest : Units) :
    (scalar? (UTF16.readHead u rest).point.val).isSome = !(UTF16.readHead u rest).unpaired := by
  have single : (scalar? (UTF16.readOne u).point.val).isSome = !(UTF16.readOne u).unpaired := by
    rw [scalar_isSome]
    apply Bool.eq_iff_iff.mpr
    simp only [UTF16.readOne,UTF16.single,UTF16.lead,UTF16.trail]
    grind
  cases rest with
  | nil => exact single
  | cons v vs =>
    by_cases h : UTF16.lead u ∧ UTF16.trail v
    · simp only [UTF16.readHead,h]
      rw [scalar_isSome]
      apply decide_eq_true
      apply Or.inr; change 57344 ≤ 65536 + (u.val - 55296) * 1024 + (v.val - 56320); omega
    · simpa only [UTF16.readHead,h,↓reduceDIte] using single

/-- Test the code unit against the allowed set *before* combining surrogates. -/
def encodeUnits (extra : Units) : Units → Result Units
  | [] => .ok []
  | u :: rest => do
    if alwaysUnescaped u || extra.contains u then
      return u :: (← encodeUnits extra rest)
    let read := UTF16.readHead u rest
    let some p := scalar? read.point.val | throw .uriError
    return (utf8 p).flatMap escape ++ (← encodeUnits extra (rest.drop (read.count - 1)))
termination_by us => us.length
decreasing_by all_goals simp <;> omega

def encode (s extra : JSString) : Program JSString := do
  buildString (← Program.fromResult (encodeUnits extra.val s.val))

def leadingOnes (b : Octet) : Nat :=
  if b.val < 128 then 0 else if b.val < 192 then 1
  else if b.val < 224 then 2 else if b.val < 240 then 3
  else if b.val < 248 then 4 else if b.val < 252 then 5
  else if b.val < 254 then 6 else if b.val < 255 then 7 else 8

theorem utf8_width (p : Scalar) :
    (utf8 p).length = max 1 (leadingOnes ((utf8 p).headD 0)) := by
  unfold utf8
  dsimp only
  (repeat' split) <;> simp only [List.length_cons,List.length_nil,List.headD_cons,leadingOnes] <;>
    grind

/-- Decode translates a failed hex parse to a thrown URIError. -/
def readOctet (r : Realm) (a b : Unit16) : Program Octet := do
  let .inl n ← parseHexOctet r a b | .raise .uriError
  return n

def readMore (r : Realm) : Nat → Units → Program (List Octet)
  | 0,_ => return []
  | _ + 1,[] | _ + 1,[_] | _ + 1,[_,_] => .raise .uriError
  | count + 1,pct :: a :: b :: rest => do
    unless pct = 37 do return ← .raise .uriError
    let octet ← readOctet r a b
    return octet :: (← readMore r count rest)

def multibyteSegment (octets : List Octet) (width : Nat) : Program (Units × Nat) := do
  let some p := decodeUTF8 octets | .raise .uriError
  return (UTF16.encode p.val,2 + 3 * (width-1))

/-- The count measures additional units consumed after the leading percent. -/
def escapedSegment (r : Realm) (preserve : Units) : Units → Program (Units × Nat)
  | [] | [_] => .raise .uriError
  | a :: b :: rest => do
    let first ← readOctet r a b
    let n := leadingOnes first
    if n = 0 then
      let ascii : Unit16 := ⟨first.val,by omega⟩
      return (if preserve.contains ascii then [37,a,b] else [ascii],2)
    if n = 1 ∨ n > 4 then return ← .raise .uriError
    let octets ← readMore r (n-1) rest
    multibyteSegment (first :: octets) n

def decodeUnits (r : Realm) (preserve : Units) : Units → Program Units
  | [] => return []
  | u :: rest => do
    if u = 37 then
      let (segment,count) ← escapedSegment r preserve rest
      return segment ++ (← decodeUnits r preserve (rest.drop count))
    return u :: (← decodeUnits r preserve rest)
termination_by us => us.length
decreasing_by all_goals simp <;> omega

def decode (r : Realm) (s preserve : JSString) : Program JSString := do
  buildString (← decodeUnits r preserve.val s.val)

def encodeURI (r : Realm) (uri : Value) : Program Value := do
  return .string (← encode (← interpret (toJSString r.options uri)) reserved)

def encodeURIComponent (r : Realm) (component : Value) : Program Value := do
  return .string (← encode (← interpret (toJSString r.options component)) .empty)

def decodeURI (r : Realm) (uri : Value) : Program Value := do
  return .string (← decode r (← interpret (toJSString r.options uri)) reserved)

def decodeURIComponent (r : Realm) (component : Value) : Program Value := do
  return .string (← decode r (← interpret (toJSString r.options component)) .empty)

end Ecma262.Runtime.URI

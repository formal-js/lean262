module


@[expose] public section

namespace Ecma262
abbrev Unit16 := Fin 65536
abbrev CodePoint := Fin 1114112
abbrev Units := List Unit16
abbrev JSString := { u : Units // u.length < 2^53 }

namespace JSString
def empty : JSString := ⟨[], by decide⟩
def matchAt (s needle : JSString) (i : Nat) : Bool :=
  (s.val.drop i).take needle.val.length == needle.val

def indexOf (s needle : JSString) (start : Nat) : Option Nat :=
  (List.range' start (s.val.length + 1 - (start + needle.val.length))).find? (matchAt s needle)

def lastIndexOf (s needle : JSString) (start : Nat)
    (_ : start + needle.val.length ≤ s.val.length) : Option Nat :=
  (List.range (start+1)).reverse.find? (matchAt s needle)

theorem indexOf_none_iff (s needle : JSString) (start : Nat) :
    indexOf s needle start = none ↔
    ∀ i, start ≤ i → i + needle.val.length ≤ s.val.length →
      (s.val.drop i).take needle.val.length ≠ needle.val := by
  simp only [indexOf, List.find?_eq_none, List.mem_range'_1, matchAt, beq_iff_eq]
  constructor
  · intro h i lo hi; exact h i ⟨lo, by omega⟩
  · intro h i bounds; exact h i bounds.1 (by omega)

theorem lastIndexOf_none_iff (s needle : JSString) (start : Nat) (h) :
    lastIndexOf s needle start h = none ↔
    ∀ i, i ≤ start → (s.val.drop i).take needle.val.length ≠ needle.val := by
  simp [lastIndexOf, List.find?_eq_none, matchAt, Nat.lt_succ_iff]
end JSString

namespace UTF16
def lead (u : Unit16) : Prop := 55296 ≤ u.val ∧ u.val < 56320
def trail (u : Unit16) : Prop := 56320 ≤ u.val ∧ u.val < 57344
instance (u : Unit16) : Decidable (lead u) := by unfold lead; infer_instance
instance (u : Unit16) : Decidable (trail u) := by unfold trail; infer_instance

def encode (p : CodePoint) : Units :=
  if h : p.val < 65536 then [⟨p.val, h⟩]
  else [⟨55296 + (p.val - 65536) / 1024, by omega⟩,
        ⟨56320 + (p.val - 65536) % 1024, by omega⟩]

def single (u : Unit16) : CodePoint := ⟨u.val, by omega⟩
def pair (u v : Unit16) (h : lead u ∧ trail v) : CodePoint :=
  ⟨65536 + (u.val - 55296) * 1024 + (v.val - 56320), by
    unfold lead trail at h; omega⟩

theorem encode_single (u : Unit16) : encode (single u) = [u] := by
  simp [encode, single, u.isLt]

theorem encode_pair (u v : Unit16) (h : lead u ∧ trail v) :
    encode (pair u v h) = [u,v] := by
  unfold encode pair
  simp only
  split
  · omega
  · simp only [List.cons.injEq, Fin.ext_iff]
    unfold lead trail at h
    exact ⟨by omega, by omega, True.intro⟩

structure Read where
  point : CodePoint
  count : Nat
  unpaired : Bool
  deriving DecidableEq

def readOne (u : Unit16) : Read :=
  ⟨single u, 1, decide (lead u ∨ trail u)⟩

def readHead (u : Unit16) (rest : Units) : Read :=
  match rest with
  | [] => readOne u
  | v :: _ => if h : lead u ∧ trail v then ⟨pair u v h, 2, false⟩ else readOne u

def codePointAt (s : JSString) (i : Fin s.val.length) : Read :=
  readHead s.val[i.val] (s.val.drop (i.val + 1))

def scan : Units → List Read
  | [] => []
  | [u] => [readOne u]
  | u :: v :: rest =>
    if h : lead u ∧ trail v then ⟨pair u v h, 2, false⟩ :: scan rest
    else readOne u :: scan (v :: rest)

def stringToCodePoints (s : JSString) := (scan s.val).map Read.point
def wellFormed (s : JSString) : Bool := (scan s.val).all (!·.unpaired)
def repair (r : Read) : Units := if r.unpaired then [65533] else encode r.point

theorem scan_roundtrip (us : Units) : (scan us).flatMap (fun r => encode r.point) = us := by
  induction us using scan.induct with
  | case1 => rfl
  | case2 u => simp [scan, readOne, encode_single]
  | case3 u v rest h ih => simp [scan, h, encode_pair, ih]
  | case4 u v rest h ih => simp [scan, h, readOne, encode_single, ih]

theorem repair_length (us : Units) : ((scan us).flatMap repair).length = us.length := by
  have one (u : Unit16) : (repair (readOne u)).length = 1 := by
    unfold repair; split <;> simp [readOne, encode_single]
  induction us using scan.induct with
  | case1 => rfl
  | case2 u => simp [scan, one]
  | case3 u v rest h ih =>
    simp [scan, h, repair, encode_pair, ih] at *
  | case4 u v rest h ih => simp [scan, h, one, ih, Nat.add_comm]

def toWellFormed (s : JSString) : JSString :=
  ⟨(scan s.val).flatMap repair, by rw [repair_length]; exact s.property⟩
end UTF16
end Ecma262

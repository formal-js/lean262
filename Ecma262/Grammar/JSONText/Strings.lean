module

public import Ecma262.Runtime.JSONParse

@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime.JSON NumericText

/- ECMA-404 §9. Each four-digit escape contributes exactly one UTF-16
code unit. There is no condition that an escaped or raw surrogate be
paired. An unescaped supplementary code point contributes both units. -/
def Hex (c : Nat) : Prop :=
  (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)

def quad (a b c d : Unit16) : Nat :=
  4096 * digitValue a.val + 256 * digitValue b.val + 16 * digitValue c.val + digitValue d.val

def Quad (a b c d u : Unit16) : Prop :=
  Hex a.val ∧ Hex b.val ∧ Hex c.val ∧ Hex d.val ∧ quad a b c d = u.val

def Short (u : Unit16) : Prop := u.val ∈ [34,92,47,98,102,110,114,116]

inductive Body : Units → Units → Prop where
  | close : Body [34] []
  | plain (allowed : 32 ≤ u.val ∧ u.val ≠ 34 ∧ u.val ≠ 92) (rest : Body xs ys) :
      Body (u::xs) (u::ys)
  | escape (allowed : Short v) (value : characterEscape v.val = u.val) (rest : Body xs ys) :
      Body (92::v::xs) (u::ys)
  | unicode (digits : Quad a b c d u) (rest : Body xs ys) :
      Body (92::117::a::b::c::d::xs) (u::ys)

def Quoted (source value : JSString) : Prop :=
  ∃ tail, source.val = 34 :: tail ∧ Body tail value.val

theorem hex_equiv (c : Nat) : digitValue c < 16 ↔ Hex c := by
  unfold digitValue Hex
  repeat' first | omega | split

theorem read_quad (a b c d : Unit16) (n : Nat) :
    readDigits ⟨16,by decide⟩ [a.val,b.val,c.val,d.val] = some n ↔
    Hex a.val ∧ Hex b.val ∧ Hex c.val ∧ Hex d.val ∧ quad a b c d = n := by
  simp only [readDigits,List.foldlM,guard,← hex_equiv,quad]
  by_cases ha : digitValue a.val < 16
  · by_cases hb : digitValue b.val < 16
    · by_cases hc : digitValue c.val < 16
      · by_cases hd : digitValue d.val < 16
        · simp [ha,hb,hc,hd]; omega
        · simp [ha,hb,hc,hd]; intro impossible; contradiction
      · simp [ha,hb,hc]; intro impossible; contradiction
    · simp [ha,hb]; intro impossible; contradiction
  · simp [ha]; intro impossible; contradiction

theorem Body.bound (h : Body xs ys) : ys.length < xs.length := by
  induction h <;> simp_all <;> omega

theorem Short.facts (h : Short v) :
    (v.val == 117) = false ∧ characterEscape v.val < 65536 := by
  simp [Short] at h
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem Body.decode (h : Body xs ys) : Parser.decodeStringTail xs = some ys := by
  induction h with
  | close => rfl
  | plain allowed rest ih =>
    rw [Parser.decodeStringTail.eq_def]
    simp [allowed,ih,guard]
  | @escape v _ _ u allowed value rest ih =>
    have ok : [34,92,47,98,102,110,114,116].contains v.val := List.contains_iff_mem.mpr allowed
    rw [Parser.decodeStringTail.eq_def]
    simp only [show (92 : Unit16).val = 92 from rfl,allowed.facts.1,ok,value,ih,guard]
    simp
  | @unicode a b c d u _ _ digits rest ih =>
    have read := (read_quad a b c d u.val).mpr digits
    rw [Parser.decodeStringTail.eq_def]
    simp [show (92 : Unit16).val = 92 from rfl,show (117 : Unit16).val = 117 from rfl,
      read,u.isLt,ih]

theorem decode_sound (ok : Parser.decodeStringTail xs = some ys) : Body xs ys := by
  induction xs using Parser.decodeStringTail.induct generalizing ys with
  | case1 => contradiction
  | case2 u xs q =>
    rw [Parser.decodeStringTail.eq_def] at ok
    simp [q,guard,Option.bind_eq_some_iff] at ok
    have eq : u = (34 : Unit16) := Fin.ext (beq_iff_eq.mp q)
    obtain ⟨rfl,rfl⟩ := ok
    subst u
    exact .close
  | case3 u nq slash v esc a b c d more _ ih =>
    rw [Parser.decodeStringTail.eq_def] at ok
    simp [nq,slash,esc,Option.bind_eq_some_iff] at ok
    obtain ⟨n,read,decoded⟩ := ok
    obtain ⟨small,ys,tail,rfl⟩ := decoded
    have e1 : u = (92 : Unit16) := Fin.ext (beq_iff_eq.mp slash)
    have e2 : v = (117 : Unit16) := Fin.ext (beq_iff_eq.mp esc)
    subst u v
    exact .unicode ((read_quad a b c d n).mp read) (ih tail)
  | case4 u nq slash v tail esc short _ =>
    rw [Parser.decodeStringTail.eq_def] at ok
    simp [nq,slash,esc,↓reduceIte] at ok
    repeat' split at ok <;> try contradiction
    all_goals exact False.elim (short _ _ _ _ _ (by first | rfl | assumption))
  | case5 u nq slash v tail ne _ ih =>
    rw [Parser.decodeStringTail.eq_def] at ok
    simp [nq,slash,ne,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨valid,decoded⟩ := ok
    obtain ⟨small,ys,tail,rfl⟩ := decoded
    have e1 : u = (92 : Unit16) := Fin.ext (beq_iff_eq.mp slash)
    subst u
    exact .escape (by simp [Short]; omega) rfl (ih tail)
  | case6 u xs nq slash missing _ =>
    cases xs with
    | nil => simp [Parser.decodeStringTail,nq,slash] at ok
    | cons => exact False.elim (missing _ _ rfl)
  | case7 u xs nq nb ih =>
    rw [Parser.decodeStringTail.eq_def] at ok
    simp [nq,nb,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨bound,ys,tail,rfl⟩ := ok
    exact .plain ⟨bound,by simpa using nq,by simpa using nb⟩ (ih tail)

theorem decode_exact (xs ys : Units) : Parser.decodeStringTail xs = some ys ↔ Body xs ys :=
  ⟨decode_sound,Body.decode⟩

end Ecma262.Grammar.JSONText

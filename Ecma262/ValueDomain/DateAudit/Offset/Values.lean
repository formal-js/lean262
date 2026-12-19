module

public import Ecma262.ValueDomain.DateAudit.Offset.Scanner
public import Ecma262.ValueDomain.Numeric
public import Ecma262.IndexProof.Scanner
public import Ecma262.Grammar.StringNumeric.NumberEquivalence
public import Ecma262.Runtime.ParseScript

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric TimeZone NumericText

/-- ! SnapToInteger(s, ~reject~) with no bounds, for a String argument.
ToNumber of a String is StringToNumber. The assertion requires a finite
integral Number, and the result is its mathematical value. Input length
and the existence of an exact integer result are proved below. -/
def ReadValue (choice : Choice) (s : JSString) (z : Int) :=
  ∃ n, StringToNumber choice s n ∧ mathematical (.number n) = some (.ofInt z)

theorem read_value (choice : Choice) (s : JSString) (xs : List Nat)
    (eq : s.val.map Fin.val = xs) (valid : DecimalMV.Valid xs)
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 9) (z : Int) :
    ReadValue choice s z ↔ z = DecimalMV.value xs := by
  have chars : DecimalChars xs := by intro d hd;have := valid d hd;omega
  have clean := trim_body s [] xs [] (by simp [eq]) (by simp) (by simp) chars.plain.clean
  have ne : xs ≠ [] := by intro e;rw [e] at lo;contradiction
  have scanned := Index.evaluated choice _ _ _ clean ne chars.no_base
    (Index.short_number choice valid ne (by omega))
  have bound := Nat.lt_of_lt_of_le (DecimalMV.value_lt xs valid)
    (Nat.pow_le_pow_right (by decide) hi)
  have math := ofInt_representable (DecimalMV.value xs) (by omega)
  simp only [ReadValue,number_iff,scanned,exists_eq_left',math,Option.some.injEq,Real.ofInt_inj]
  exact eq_comm

theorem encoded {xs : List Nat} (ok : Allowed xs) :
    ((xs.map point).flatMap UTF16.encode).map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have good := ok c (by simp)
    have small : (point c).val = c := Nat.mod_eq_of_lt (by omega)
    have lt : (point c).val < 65536 := by omega
    have tail := ih (fun d hd => ok d (by simp [hd]))
    rw [List.map_cons,List.flatMap_cons,UTF16.encode,dite_eq_left lt,List.map_append,tail]
    simp [small]

theorem text {xs : List Nat} (ok : Allowed xs) (hi : xs.length ≤ 10) :
    ∃ s, UTF16.codePointsToString (xs.map point) = some s ∧ s.val.map Fin.val = xs := by
  have eq := encoded ok
  have len := congrArg List.length eq
  rw [List.length_map] at len
  have small : ((xs.map point).flatMap UTF16.encode).length < 2^53 := by omega
  exact ⟨⟨_,small⟩,by rw [UTF16.codePointsToString,dite_eq_left small],eq⟩

/-- ! SnapToInteger(CodePointsToString(the source text matched by a
node), ~reject~). This applies to Hour and to each MinuteSecond. -/
def Component (choice : Choice) (xs : List Nat) (z : Int) :=
  ∃ s, UTF16.codePointsToString (xs.map point) = some s ∧ ReadValue choice s z

theorem component (choice : Choice) (pair : Pair n xs) (z : Int) :
    Component choice xs z ↔ z = DecimalMV.value xs := by
  obtain ⟨s,eq,h⟩ := text (pair_allowed pair) (by rw [pair.2.1];decide)
  have len := pair.2.1
  simp only [Component,eq,Option.some.injEq,exists_eq_left']
  exact read_value choice _ _ h pair.1 (by omega) (by omega) _

/-- The steps for a present TemporalDecimalFraction, whose text includes
the separator. Eight zeros are appended, and the substring from 1 to 10 is
read by ! SnapToInteger(_, ~reject~). The fraction has at least one digit,
so the padded String has at least ten code units. -/
def NanoComponent (choice : Choice) (xs : List Nat) (z : Int) :=
  ∃ a b c : JSString, UTF16.codePointsToString (xs.map point) = some a ∧
    b.val = a.val ++ List.replicate 8 48 ∧ 10 ≤ b.val.length ∧
    c.val = (b.val.drop 1).take 9 ∧ ReadValue choice c z

theorem eight_zeros {ds : List Nat} (lo : 1 ≤ ds.length) :
    (ds ++ List.replicate 8 48).take 9 = padded ds := by
  have nine : List.replicate 9 48 = List.replicate 8 48 ++ [48] := by decide
  rw [padded,nine,← List.append_assoc]
  exact (List.take_append_of_le_length (l₁ := ds ++ List.replicate 8 48) (l₂ := [48])
    (by simp;omega)).symm

theorem nano_component (choice : Choice) (frac : Fraction xs) (z : Int) :
    NanoComponent choice xs z ↔ z = DecimalMV.value (nsDigits xs) := by
  have all := fraction_allowed (.inr frac)
  obtain ⟨c,ds,rfl,_,lo,hi,h⟩ := frac
  obtain ⟨a,eq,units⟩ := text all (by rw [List.length_cons];omega)
  have len := congrArg List.length units
  rw [List.length_map,List.length_cons] at len
  let b : JSString := ⟨a.val ++ List.replicate 8 48,by simp;omega⟩
  let d : JSString := ⟨(b.val.drop 1).take 9,by simp;omega⟩
  have room : 10 ≤ b.val.length := by simp [b];omega
  have ready : d.val.map Fin.val = padded ds := by
    change (((a.val ++ List.replicate 8 48).drop 1).take 9).map Fin.val = _
    rw [List.map_take,List.map_drop,List.map_append,units,List.map_replicate]
    exact eight_zeros lo
  obtain ⟨valid,width⟩ := padded_valid h
  have val := read_value choice _ _ ready valid (by omega) (by omega) z
  simp only [NanoComponent,eq,Option.some.injEq]
  constructor
  · rintro ⟨_,other,y,rfl,eqb,_,eqy,r⟩
    have same : y = d := Subtype.ext (by rw [eqy,eqb])
    subst y;exact val.mp r
  exact fun v => ⟨a,b,d,rfl,rfl,room,rfl,val.mpr v⟩

end Ecma262.ValueDomain.DateAudit.Offset

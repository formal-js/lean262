module

public import Ecma262.Grammar.StringNumeric.NumberEquivalence
public import Ecma262.Grammar.StringNumeric.Equivalence

@[expose] public section

namespace Ecma262.StringNumericAudit
open Grammar Grammar.StringNumeric NumericText

/-- Keep an explicit plus separate from an absent sign. In particular
a sign is not an option in the non-decimal productions. -/
inductive Sign where
  | absent | plus | minus

def Sign.write : Sign → List Nat → List Nat
  | .absent, ds => ds
  | .plus, ds => 43 :: ds
  | .minus, ds => 45 :: ds

def Sign.negative : Sign → Bool
  | .minus => true
  | _ => false

def Sign.number (a : Sign) (x : Number) := if a.negative then x.unaryMinus else x
def Sign.integer (a : Sign) (xs : List Nat) := Number.signed a.negative (DecimalMV.value xs)

/-- Magnitude of a non-decimal digit sequence, without a Number conversion. -/
def magnitude (b : Base) (digits : List Nat) : Nat :=
  digits.foldl (fun acc d => acc * b.radix.val + digitValue d) 0

inductive RadixForm : List Nat → Nat → Prop where
  | prefixDigits (pref : PrefixGrammar nt b lower upper) (letter : c = lower ∨ c = upper)
      (nonempty : ds ≠ []) (allowed : ∀ d ∈ ds, d ∈ b.codes) :
      RadixForm (48 :: c :: ds) (magnitude b ds)

inductive Signed : List Nat → Int → Prop where
  | digits (a : Sign) (valid : DecimalMV.Valid ds) (nonempty : ds ≠ []) :
      Signed (a.write ds) (a.integer ds)

inductive Exponent : List Nat → Int → Prop where
  | absent : Exponent [] 0
  | present (mark : c = 69 ∨ c = 101) (digits : Signed ds e) : Exponent (c :: ds) e

/-- The dot flag distinguishes e.g. 1. from 1, and the missing whole
part is permitted only when a dot and at least one fraction digit occur. -/
structure Mantissa (w f : List Nat) (dot : Bool) : Prop where
  whole : DecimalMV.Valid w
  fraction : DecimalMV.Valid f
  nodot : dot = false → f = []
  nonempty : w ++ f ≠ []

/-- Chosen coefficient and power are exact mathematical values, before
binary rounding. The sign is applied to the rounded Number. -/
def finite (a : Sign) (w f : List Nat) (e : Int) (choice : Choice) :=
  let mv := decimalParts w f e
  let (coeff,power) := DecimalMV.chosen choice mv
  a.number (DecimalMV.toNumber coeff power)

/-- The same spelling carries two interpretations. Absence of a BigInt
is a syntactic property, even if the resulting Number is an integer. -/
inductive Middle : List Nat → (Choice → Number) → Option Int → Prop where
  | radix (base : RadixForm ds n) : Middle ds (fun _ => Number.ofInt n) (some (Int.ofNat n))
  | infinity (a : Sign) : Middle (a.write infinityText) (fun _ => .inf a.negative) none
  | decimal (a : Sign) (m : Mantissa w f dot) (exp : Exponent es e) :
      Middle (a.write (mantissa w f dot ++ es)) (finite a w f e)
        (if dot || !es.isEmpty then none else some (a.integer w))

inductive Spelling : List Nat → (Choice → Number) → Option Int → Prop where
  | empty (all : Spaces xs) : Spelling xs (fun _ => .zero) (some 0)
  | padded (before : Spaces l) (body : Middle xs number integer) (after : Spaces r) :
      Spelling (l ++ xs ++ r) number integer

variable {b : Base} {xs ds : List Nat} {n : Nat} {z : Int} {a : Sign}

theorem Sign.read (a : Sign) (off : sign xs = (false,xs)) :
    sign (a.write xs) = (a.negative,xs) := by cases a <;> first | rfl | exact off

theorem read_magnitude (ok : ∀ d ∈ ds, d ∈ b.codes) (ne : ds ≠ []) :
    readDigits b.radix ds = some (magnitude b ds) := by
  let step (acc d : Nat) : Option Nat := do
    guard (digitValue d < b.radix.val)
    return acc * b.radix.val + digitValue d
  have aux (xs : List Nat) (h : ∀ d ∈ xs, d ∈ b.codes) (k : Nat) :
      xs.foldlM step k = some (xs.foldl (fun a d => a * b.radix.val + digitValue d) k) := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      have lt := (b.mem_codes x).mp (h x (.head _))
      have eq : step k x = some (k * b.radix.val + digitValue x) := by simp [step,guard,lt]
      rw [List.foldlM_cons,List.foldl_cons,eq]
      exact ih (fun d m => h d (.tail _ m)) _
  cases ds with
  | nil => contradiction
  | cons x xs => exact aux _ ok 0

theorem RadixForm.scanned (p : RadixForm xs n) : nonDecimal xs = some n := by
  cases p with
  | prefixDigits g m ne ok => rw [(g.marker m).2]; exact read_magnitude ok ne

theorem of_radix (p : nonDecimal xs = some n) : RadixForm xs n := by
  have prefixOk {c lower upper nt b ds} (g : PrefixGrammar nt b lower upper)
      (mark : c = lower ∨ c = upper) (scan : readDigits b.radix ds = some n) :
      RadixForm (48 :: c :: ds) n := by
    obtain ⟨ne,h⟩ := (read_iff ..).mp ⟨_,scan⟩
    have valid : ∀ d ∈ ds, d ∈ b.codes := fun d m => (b.mem_codes _).mpr (h d m)
    cases Option.some.inj (scan.symm.trans (read_magnitude valid ne))
    exact .prefixDigits g mark ne valid
  unfold nonDecimal at p
  split at p
  · split at p
    · exact prefixOk .hex (Or.symm ‹_ ∨ _›) p
    split at p
    · exact prefixOk .binary (Or.symm ‹_ ∨ _›) p
    split at p
    · exact prefixOk .octal (Or.symm ‹_ ∨ _›) p
    contradiction
  contradiction

theorem Signed.scanned (p : Signed xs z) : signedInteger xs = some z := by
  cases p with
  | digits a valid ne => exact signed_integer _ _ _ (a.read (sign_decimal valid)) valid ne

theorem of_signed (p : signedInteger xs = some z) : Signed xs z := by
  generalize eq : sign xs = pair
  obtain ⟨neg,ds⟩ := pair
  have read : ∃ n, readDigits decimal ds = some n := by
    unfold signedInteger at p
    rw [eq] at p
    cases h : readDigits decimal ds with
    | none => simp [h] at p
    | some _ => exact ⟨_,rfl⟩
  obtain ⟨ne,h⟩ := (read_iff ..).mp read
  have valid : DecimalMV.Valid ds := fun c m => (decimal_test c).mp (h c m)
  cases Option.some.inj (p.symm.trans (signed_integer _ _ _ eq valid ne))
  unfold sign at eq
  split at eq
  · cases eq; exact .digits .plus valid ne
  · cases eq; exact .digits .minus valid ne
  · cases eq; exact .digits .absent valid ne

theorem Exponent.scanned (p : Exponent xs z) : ExponentText xs z := by
  cases p with
  | absent => exact .absent
  | present mark ds => exact .present mark ds.scanned

theorem of_exponent (p : ExponentText xs z) : Exponent xs z := by
  cases p with
  | absent => exact .absent
  | present mark read => exact .present mark (of_signed read)

end Ecma262.StringNumericAudit

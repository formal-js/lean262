module

public import Ecma262.StringNumericAudit.Trees

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.StringNumericAudit
open Grammar Grammar.StringNumeric NumericText

variable {n : Choice → Number} {z : Option Int} {s : JSString} {choice : Choice}

/-- Exact midpoint between +0 and the least positive subnormal, including
the tie because zero has even significand. Apply it to the chosen decimal,
so the result also covers the implementation-defined rounding branch. -/
def roundsToZero (choice : Choice) (w f : List Nat) (e : Int) : Prop :=
  let (c,p) := DecimalMV.chosen choice (decimalParts w f e)
  2 * (c * 10^p.toNat * Number.scale) ≤ 10^(-p).toNat

private theorem positive (num den : Nat) (h : den > 0) :
    Number.roundTicks false num den h ≠ .negZero := by
  unfold Number.roundTicks
  dsimp only
  split <;> simp [Number.negZero]

private theorem minus (x : Number) : x.unaryMinus = .negZero ↔ x = .zero := by
  cases x <;> simp [Number.unaryMinus,Number.negZero,Number.zero]

private theorem sign_zero (a : Sign) (num den : Nat) (h : den > 0) :
    a.number (Number.roundTicks false num den h) = .negZero ↔
      a = .minus ∧ 2*num ≤ den := by
  have helper (x : Number) (nz : x ≠ .negZero) (z : x = .zero ↔ 2*num ≤ den) :
      a.number x = .negZero ↔ a = .minus ∧ 2*num ≤ den := by
    cases a with
    | absent | plus => exact ⟨fun eq => (nz eq).elim,fun bad => by cases bad.1⟩
    | minus => exact (minus x).trans (by simp only [z,true_and])
  exact helper _ (positive num den h) (Number.roundTicks_zero_iff false num den h)

theorem finite_zero (a : Sign) (w f : List Nat) (e : Int) (choice : Choice) :
    finite a w f e choice = .negZero ↔ a = .minus ∧ roundsToZero choice w f e := by
  let pair := DecimalMV.chosen choice (decimalParts w f e)
  change a.number (DecimalMV.toNumber pair.1 pair.2) = .negZero ↔
    a = .minus ∧ 2 * (pair.1 * 10^pair.2.toNat * Number.scale) ≤ 10^(-pair.2).toNat
  unfold DecimalMV.toNumber
  exact sign_zero a _ _ _

/-- Classification by raw code units, with independent left and right
StrWhiteSpace? and the exact unsigned decimal production. -/
inductive NegativeZero (choice : Choice) : List Nat → Prop where
  | decimal (before : Spaces l) (m : Mantissa w f dot) (exp : Exponent es e)
      (after : Spaces r) (small : roundsToZero choice w f e) :
      NegativeZero choice (l ++ (45 :: (mantissa w f dot ++ es)) ++ r)

theorem Spelling.negative (p : Spelling xs n z) (eq : n choice = .negZero) :
    NegativeZero choice xs := by
  cases p with
  | empty => exact (show Number.zero ≠ .negZero by decide) eq |>.elim
  | padded left body right =>
    cases body with
    | infinity => contradiction
    | @radix ds k base =>
      unfold Number.ofInt at eq
      rw [decide_eq_false (show ¬(k : Int) < 0 by omega)] at eq
      exact (positive _ _ _ eq).elim
    | decimal a m exp =>
      obtain ⟨rfl,small⟩ := (finite_zero ..).mp eq
      exact .decimal left m exp right small

theorem negative_iff (choice : Choice) (s : JSString) :
    stringToNumber choice s = .negZero ↔ NegativeZero choice (s.val.map Fin.val) := by
  constructor
  · intro eq
    have numeric : stringToNumber choice s ≠ .nan := by rw [eq]; simp [Number.negZero]
    obtain ⟨_,_,h⟩ := (number_iff_spelling s).mp (number_complete choice s numeric)
    exact h.negative ((h.values.1 choice).1.symm.trans eq)
  · intro h
    generalize raw : s.val.map Fin.val = us at h
    cases h with
    | decimal before m exp after small =>
      have h := Spelling.padded before (.decimal .minus m exp) after
      unfold Sign.write at h
      rw [← raw] at h
      exact (h.values.1 choice).1.trans ((finite_zero ..).mpr ⟨rfl,small⟩)

theorem zero_digits {w f : List Nat} (zero : ∀ d ∈ w ++ f, d = 48)
    (e : Int) (choice : Choice) : roundsToZero choice w f e := by
  have drop : DecimalMV.skipZero (w ++ f) = [] := by
    have := List.dropWhile_append_of_pos (p := fun d => d == 48) (l₂ := [])
      (show ∀ d ∈ w ++ f, (d == 48) = true from fun d m => beq_iff_eq.mpr (zero d m))
    simpa [DecimalMV.skipZero] using this
  simp [roundsToZero,DecimalMV.chosen,decimalParts,drop]

private theorem skipped (xs : List Nat) (h : DecimalMV.skipZero xs = []) :
    ∀ d ∈ xs, d = 48 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = 48
    · subst x
      have ok : DecimalMV.skipZero xs = [] := h
      exact fun _ hd => (List.mem_cons.mp hd).elim id (ih ok _)
    · simp [DecimalMV.skipZero,eq] at h

set_option exponentiation.threshold 2200 in
/-- A nonzero integral magnitude cannot underflow, even when it has
more than twenty significant digits and the host selects truncation. -/
theorem integer_zero (choice : Choice) (ds : List Nat) (valid : DecimalMV.Valid ds)
    (small : roundsToZero choice ds [] 0) : ∀ d ∈ ds, d = 48 := by
  by_cases zero : DecimalMV.skipZero ds = []
  · exact skipped ds zero
  let raw := DecimalMV.skipZero ds
  let sig := DecimalMV.stripEnd raw
  let power := (raw.length : Int) - sig.length
  let shift := sig.length - 20
  let a := DecimalMV.value (sig.take 20)
  let coeff := if shift > 0 && choice (DecimalMV.value sig) power then a+1 else a
  have pos : 0 < a := (DecimalMV.first_twenty valid zero).1
  have coeffPos : 0 < coeff := by unfold coeff; split <;> omega
  have short : sig.length ≤ raw.length := by
    obtain ⟨tail,eq,_⟩ := DecimalMV.trailing_zeros raw
    have length := congrArg List.length eq
    rw [List.length_append] at length
    unfold sig; omega
  have nz : (DecimalMV.skipZero ds).isEmpty = false := by simp [zero]
  simp only [roundsToZero,decimalParts,List.append_nil,List.length_nil,
    Int.natCast_zero,Int.sub_zero,DecimalMV.chosen,nz,Bool.false_eq_true,ite_false,
    Int.zero_add] at small
  change 2 * (coeff * 10^(power + shift).toNat * Number.scale) ≤ 10^(-(power + shift)).toNat at small
  have under : (-(power + shift)).toNat = 0 := by unfold power; omega
  rw [under,Nat.pow_zero] at small
  have scalePos : 0 < Number.scale := by unfold Number.scale; exact Nat.pow_pos (by decide)
  have positive : 0 < coeff * 10^(power + shift).toNat * Number.scale :=
    Nat.mul_pos (Nat.mul_pos coeffPos (Nat.pow_pos (by decide))) scalePos
  omega

end Ecma262.StringNumericAudit

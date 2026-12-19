module

public import Ecma262.RoundingProof
public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Grammar

/-- Base-ten digit sequence and an exact integer power of ten.
Digits retain spelling, so fractional leading zeroes are counted. -/
structure DecimalMV where
  digits : List Nat
  exponent : Int
  deriving DecidableEq, Repr

namespace DecimalMV
set_option exponentiation.threshold 2200

def Valid (ds : List Nat) := ∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57

def value (ds : List Nat) : Nat := ds.foldl (fun n d => 10*n + (d-48)) 0

def validDigits (ds : List Nat) : Bool := ds.all fun d => 48 ≤ d && d ≤ 57

theorem valid_iff (ds : List Nat) : validDigits ds = true ↔ Valid ds := by
  simp [validDigits,Valid]

theorem accumulate (ds : List Nat) (a : Nat) :
    ds.foldl (fun n d => 10*n + (d-48)) a = a * 10^ds.length + value ds := by
  induction ds generalizing a with
  | nil => simp [value]
  | cons d ds ih =>
    change ds.foldl _ (10*a + (d-48)) = _ + ds.foldl _ (10*0 + (d-48))
    rw [ih,ih,List.length_cons,Nat.pow_succ 10 ds.length,Nat.add_mul,
      Nat.mul_comm 10 a,Nat.mul_right_comm a 10, Nat.mul_assoc]
    simp [Nat.add_assoc]

theorem append (xs ys : List Nat) :
    value (xs ++ ys) = value xs * 10^ys.length + value ys := by
  unfold value
  rw [List.foldl_append,accumulate]
  rfl

theorem value_lt (xs : List Nat) (valid : Valid xs) :
    value xs < 10^xs.length := by
  induction xs with
  | nil => decide
  | cons c cs ih =>
    have hc := valid c (by simp)
    have recBound := ih (fun x hx => valid x (by simp [hx]))
    have hd : c-48+1 ≤ 10 := by omega
    have bound := Nat.mul_le_mul_right (10^cs.length) hd
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 10] at bound
    change value ([c] ++ cs) < _
    rw [append,show value [c] = c-48 by simp [value]]
    rw [List.length_cons,Nat.pow_succ 10 cs.length]
    omega

def skipZero (ds : List Nat) := ds.dropWhile (· == 48)

def stripEnd (ds : List Nat) := (skipZero ds.reverse).reverse

theorem skip_valid {ds : List Nat} (h : Valid ds) : Valid (skipZero ds) := by
  intro x hx
  have he := List.takeWhile_append_dropWhile (p := (· == 48)) (l := ds)
  apply h
  rw [← he]
  exact List.mem_append_right _ hx

theorem trim_valid {ds : List Nat} (h : Valid ds) : Valid (stripEnd ds) := by
  have hrev : Valid ds.reverse := fun c hc => h c (List.mem_reverse.mp hc)
  exact fun c hc => skip_valid hrev c (List.mem_reverse.mp hc)

theorem stripEnd_head {d : Nat} (ds : List Nat) (nz : d ≠ 48) :
    ∃ rest, stripEnd (d :: ds) = d :: rest := by
  unfold stripEnd skipZero
  rw [List.reverse_cons,List.dropWhile_append]
  split
  · exact ⟨[], by simp [nz]⟩
  · exact ⟨_,by rw [List.reverse_append]; rfl⟩

theorem first_twenty {ds : List Nat} (valid : Valid ds) (nonzero : skipZero ds ≠ []) :
    let sig := stripEnd (skipZero ds)
    0 < value (sig.take 20) ∧ value (sig.take 20) < 10^20 := by
  intro sig
  have hv : Valid sig := trim_valid (skip_valid valid)
  have vn := value_lt (sig.take 20) (fun x hx => hv x (List.mem_of_mem_take hx))
  constructor
  · have nz : ((skipZero ds).head nonzero == 48) = false := List.head_dropWhile_not _ nonzero
    unfold sig
    generalize eq : skipZero ds = ys at *
    cases ys with
    | nil => contradiction
    | cons d tail =>
      simp at nz
      obtain ⟨rest,hs⟩ := stripEnd_head tail nz
      rw [hs]
      have hd := skip_valid valid
      rw [eq] at hd
      have := hd d (by simp)
      have pos : 0 < (d-48)*10^(rest.take 19).length := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      change 0 < value ([d] ++ rest.take 19)
      rw [append,show value [d] = d-48 by simp [value]]
      omega
  · exact Nat.lt_of_lt_of_le vn (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

/-- The selected decimal before binary rounding. The implementation
choice is keyed by the whole normalized mathematical value. -/
def chosen (up : NumericText.Choice) (mv : DecimalMV) : Nat × Int :=
  let raw := skipZero mv.digits
  if raw.isEmpty then (0,0) else
    let sig := stripEnd raw
    let e := mv.exponent + (Int.ofNat raw.length - Int.ofNat sig.length)
    let n := sig.length - 20
    let a := value (sig.take 20)
    let coeff := if n > 0 && up (value sig) e then a+1 else a
    (coeff,e+n)

def round (up : NumericText.Choice) (mv : DecimalMV) :=
  NumericText.roundMVResult up mv.digits mv.exponent

/-- Exact binary rounding of the chosen decimal with no exponent
shortcuts. The denominator is positive for all signed exponents. -/
def toNumber (coeff : Nat) (power : Int) :=
  Number.roundTicks false (coeff * 10^power.toNat * Number.scale)
    (10^(-power).toNat) (Nat.pow_pos (by decide))

theorem too_large {coeff : Nat} {power : Int} (nonzero : 0 < coeff) (p : power > 308) :
    toNumber coeff power = .inf false := by
  apply (Number.roundTicks_inf_iff _ _ _ _).mpr
  rw [show (-power).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
  have h := Nat.pow_le_pow_right (n := 10) (by decide) (show 309 ≤ power.toNat by omega)
  have bound := Nat.mul_le_mul_right Number.scale (Nat.mul_le_mul nonzero h)
  exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 2 bound)

theorem too_small {coeff : Nat} {power : Int} (h : coeff ≤ 10^20) (p : power < -344) :
    toNumber coeff power = .zero := by
  apply (Number.roundTicks_zero_iff _ _ _ _).mpr
  rw [show power.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
  have pow := Nat.pow_le_pow_right (n := 10) (by decide) (show 345 ≤ (-power).toNat by omega)
  have bound := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Number.scale h)
  exact Nat.le_trans bound (Nat.le_trans (by decide) pow)

theorem round_eq (up : NumericText.Choice) (mv : DecimalMV) (valid : Valid mv.digits) :
    round up mv = toNumber (chosen up mv).1 (chosen up mv).2 := by
  let raw := skipZero mv.digits
  let sig := stripEnd raw
  let e := mv.exponent + (Int.ofNat raw.length - Int.ofNat sig.length)
  let shift := sig.length-20
  let a := value (sig.take 20)
  let coeff := if shift > 0 && up (value sig) e then a+1 else a
  let power := e+shift
  change (if raw.isEmpty then Number.zero
          else if power > 308 then .inf false
          else if power < -344 then .zero
          else toNumber coeff power) =
    toNumber (if raw.isEmpty then ((0,0) : Nat × Int) else (coeff,power)).1
      (if raw.isEmpty then ((0,0) : Nat × Int) else (coeff,power)).2
  split
  · rfl
  next h =>
    have hn : skipZero mv.digits ≠ [] := fun eq => h (by unfold raw; rw [eq]; rfl)
    have ha : 0 < a ∧ a < 10^20 := first_twenty valid hn
    have bounds : 0 < coeff ∧ coeff ≤ 10^20 := by unfold coeff; split <;> omega
    split
    · exact (too_large bounds.1 ‹power > 308›).symm
    split
    · exact (too_small bounds.2 ‹power < -344›).symm
    · rfl

theorem round_correct (up : NumericText.Choice) (mv : DecimalMV) (valid : Valid mv.digits) :
    let (c,p) := chosen up mv
    Number.NumberFor (c*10^p.toNat : Nat) (10^(-p).toNat) (round up mv) := by
  simp only [round_eq up mv valid]
  generalize chosen up mv = result
  obtain ⟨c,p⟩ := result
  have proof := Number.rational_correct (c*10^p.toNat : Nat) (10^(-p).toNat) (Nat.pow_pos (by decide))
  rw [Int.natAbs_natCast,decide_eq_false (show ¬ ((c*10^p.toNat : Nat) : Int) < 0 by omega)] at proof
  exact proof

end DecimalMV
end Ecma262.Grammar

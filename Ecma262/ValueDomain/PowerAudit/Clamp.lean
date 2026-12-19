module

public import Ecma262.ValueDomain.PowerAudit.Fixed

@[expose] public section

namespace Ecma262.ValueDomain.ClampedByte
open Number (ticks scale roundEven)
open Real Ecma262.Runtime
set_option exponentiation.threshold 2200

def half := ofTicks (↑(scale/2:Nat))

theorem half_value : half = divide 1 (ofInt 2) (ofInt_nonzero (by decide)) := by
  apply cancel (ofInt_nonzero (a := 2) (by decide))
  rw [divide_mul,half,ofTicks,boundary_mul]
  change _ = ofInt 1
  rw [ofInt,ofTicks,boundary_eq];decide +kernel

open Classical in
/-- Floor, the two strict comparisons with the half-integer, then
the parity of the floor in the exact tie case. -/
noncomputable def nearest (x : Real) : Int :=
  let f := x.floor
  if x < ofInt f + half then f
  else if ofInt f + half < x then f+1
  else if f%2 = 0 then f else f+1

theorem nearest_ticks (n : Nat) : nearest (ofTicks n) = (roundEven n scale : Int) := by
  classical
  have rem : n%scale = n - n/scale*scale := by
    have e := Nat.mod_add_div n scale
    rw [Nat.mul_comm scale] at e
    omega
  have low : n/scale*scale ≤ n := Nat.div_mul_le_self _ _
  have tie : 2*(scale/2) = scale := by decide
  rw [nearest,floor_ticks,← Int.natCast_ediv]
  dsimp only
  simp only [ofInt,half,ticks_add,← Int.natCast_mul,← Int.natCast_add]
  simp only [ofTicks,boundary_order,roundEven]
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem clamp_round (n : Nat) :
    roundEven (min n (255*scale)) scale = min 255 (roundEven n scale) := by
  have p : 0 < scale := by decide
  rcases Nat.lt_or_ge n (255*scale) with lo|ge
  · have q : n / scale < 255 := (Nat.div_lt_iff_lt_mul p).mpr lo
    rw [Nat.min_eq_left (Nat.le_of_lt lo),Nat.min_eq_right]
    simp only [roundEven]
    split <;> omega
  have q : 255 ≤ n / scale := (Nat.le_div_iff_mul_le p).mpr ge
  rw [Nat.min_eq_right ge,Number.exact_grid _ _ p,Nat.min_eq_left]
  simp only [roundEven]
  split <;> omega

theorem bytes : (0:Real) ≤ ofInt 255 := (ofInt_le 0 _).mpr (by decide)

def index : Number → Nat
  | .inf false => 255 * scale
  | .finite false m => min (ticks m) (255*scale)
  | .nan | .finite true _ | .inf true => 0

theorem clamp_value {n : Number} {v : ExtendedReal} (h : extended (.number n) = some v) :
    v.clamp 0 (ofInt 255) bytes = .finite (ofTicks (index n)) := by
  have top : ofTicks ↑(255*scale:Nat) = ofInt 255 := by
    rw [Int.natCast_mul];rfl
  cases n with
  | nan => contradiction
  | inf s =>
    cases h
    cases s
    · rw [index,top,ExtendedReal.clamp,ite_eq_right (by change ¬false = true;decide),ite_eq_left (by rfl)]
    rw [index,ExtendedReal.clamp,ite_eq_left (by rfl)]
    rfl
  | finite s m =>
    cases h
    change (ExtendedReal.finite (finite s m)).clamp 0 (ofInt 255) bytes = _
    have negative : (ExtendedReal.finite (finite s m) < .finite 0) ↔
        Number.signed s (ticks m) < 0 := by
      change boundary (2*Number.signed s (ticks m)) < boundary 0 ↔ _
      rw [boundary_order]
      omega
    have high : (ExtendedReal.finite (ofInt 255) < .finite (finite s m)) ↔
        (255*scale:Int) < Number.signed s (ticks m) := by
      change boundary (2*(255*scale:Int)) < boundary (2*Number.signed s (ticks m)) ↔ _
      rw [boundary_order]
      omega
    rw [ExtendedReal.clamp]
    cases s
    · rw [ite_eq_right (by rw [negative];simp [Number.signed])]
      split
      next up =>
        rw [high] at up
        simp only [Number.signed,Bool.false_eq_true,ite_false] at up
        rw [index,Nat.min_eq_right (by omega),top]
      next lo =>
        rw [high] at lo
        simp only [Number.signed,Bool.false_eq_true,ite_false] at lo
        rw [index,Nat.min_eq_left (by omega)]
        rfl
    rw [index]
    by_cases z : m = 0
    · rw [ite_eq_right (by rw [negative,z];decide),ite_eq_right (by rw [high,z];decide),z]
      rfl
    have nz := Number.ticks_positive m z
    rw [ite_eq_left (by rw [negative];simp [Number.signed,nz])]
    rfl

noncomputable def result (n : Number) := (ofInt (nearest (ofTicks (index n)))).toNumber

theorem non_nan {n : Number} {v : ExtendedReal} (h : extended (.number n) = some v) :
    ∃ c, v.clamp 0 (ofInt 255) bytes = .finite c ∧
      result n = (ofInt (nearest c)).toNumber :=
  ⟨_,clamp_value h,rfl⟩

theorem result_index (n : Number) :
    result n = Number.ofInt (roundEven (index n) scale) := by
  rw [result,nearest_ticks,toNumber_ofInt]

theorem nan : result .nan = .zero := by rw [result_index];decide +kernel

theorem output (n : Number) : ∃ j : Nat, j ≤ 255 ∧ result n = Number.ofInt j ∧
    mathematical (.number (result n)) = some (ofInt j) := by
  have le : index n ≤ 255 * scale := by
    cases n with
    | nan => exact Nat.zero_le _
    | inf s => cases s <;> simp [index]
    | finite s m => cases s <;> simp [index] <;> omega
  have high := clamp_round (index n)
  rw [Nat.min_eq_left le] at high
  have b : roundEven (index n) scale ≤ 255 := by omega
  rw [result_index]
  exact ⟨_,b,rfl,ofInt_representable _ (by omega)⟩

theorem steps (cfg : RealmOptions) (v : Value) : toUint8Clamp cfg v = (do
    let n ← toNumber cfg v
    return result n) := by
  unfold toUint8Clamp
  apply congrArg (Eval.bind (toNumber cfg v))
  funext n
  rw [result_index]
  cases n with
  | nan => rfl
  | inf s =>
    cases s
    · rw [index,Number.exact_grid _ _ (by decide)]
      rfl
    rfl
  | finite s m =>
    cases s
    · rw [index,clamp_round]
    rw [index]
    rfl

end Ecma262.ValueDomain.ClampedByte

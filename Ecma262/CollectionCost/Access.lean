module

public import Ecma262.ValueDomain.Real

@[expose] public section

namespace Ecma262.CollectionCost
open ValueDomain

/-- The four access-time requirements in §24. The draft leaves both
the model of time and the distribution of accesses to the implementation.
An average is indexed by the number of live entries, excluding holes. -/
inductive Kind where
  | map | set | weakMap | weakSet
  deriving DecidableEq

structure Average where
  time : Nat → Real
  nonnegative : ∀ n, Real.ofInt 0 ≤ time n

/-- A cofinal family of positive slopes 1/k. Using an integer boundary
below n/k is sufficient even for genuinely nonintegral mean times. -/
def Sublinear (a : Average) : Prop :=
  ∀ k : Nat, 0 < k → ∃ threshold, ∀ n, threshold ≤ n →
    a.time n < Real.ofInt (↑(n / k : Nat))

def Obligations (averages : Kind → Average) : Prop :=
  ∀ kind, Sublinear (averages kind)

def Small (ticks : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ threshold, ∀ n, threshold ≤ n → ticks n * k < n

theorem lt_bound (x : Real) (m : Int) : x < Real.ofInt m ↔ x.floor < m := by
  rw [← Int.not_le,Real.floor_spec]
  constructor
  · intro h
    rintro (l|eq)
    · exact Real.lt_irrefl x (Real.lt_trans h l)
    · exact Real.lt_irrefl x (by rw [eq] at h; exact h)
  · intro h
    rcases Real.trichotomy x (Real.ofInt m) with yes|eq|no
    · exact yes
    · exact False.elim (h (.inr eq.symm))
    · exact False.elim (h (.inl no))

/-- Dropping a bounded fractional part leaves the limit unchanged.
The stronger slope in the reverse implication absorbs both roundings. -/
theorem floor_iff (a : Average) : Sublinear a ↔ Small fun n => (a.time n).floor.toNat := by
  have pos (n) : 0 ≤ (a.time n).floor := (Real.floor_spec _ _).mpr (a.nonnegative n)
  constructor
  · intro good k hk
    obtain ⟨b,h⟩ := good k hk
    refine ⟨b,fun n hn => ?_⟩
    have lt := (lt_bound _ _).mp (h n hn)
    have less : (a.time n).floor.toNat < n / k := by have := pos n; omega
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right less hk) (Nat.div_mul_le_self n k)
  · intro good k hk
    obtain ⟨b,h⟩ := good (k+k) (by omega)
    refine ⟨max b (k+k),fun n hn => (lt_bound _ _).mpr ?_⟩
    have small := h n (by omega)
    change (a.time n).floor.toNat * (k+k) < n at small
    rw [Nat.mul_add] at small
    have le : (a.time n).floor.toNat + 1 ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hk, Nat.succ_mul]
      omega
    omega

theorem small_constant (c : Nat) : Small (fun _ => c) :=
  fun k _ => ⟨c*k+1, fun _ h => h⟩

theorem linear_lower {f : Nat → Nat} (k : Nat) (hk : 0 < k)
    (late : ∀ threshold, ∃ n, threshold ≤ n ∧ n ≤ f n * k) : ¬Small f := by
  intro yes
  obtain ⟨b,h⟩ := yes k hk
  obtain ⟨n,hn,slow⟩ := late b
  exact Nat.not_lt.mpr slow (h n hn)

end Ecma262.CollectionCost

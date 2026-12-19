module

public import Ecma262.NumberRendering

@[expose] public section

namespace Ecma262.Number.Rendering.Search
open Rounding
set_option exponentiation.threshold 2200

/-- The quantity q is given as a rational number of ticks, q / d. -/
def recovers (m : Magnitude) (q d : Nat) (_ : 0 < d) : Bool :=
  decide (rank q d = m.val)

theorem recovers_iff {m : Magnitude} {q d : Nat} (hd : 0 < d) :
    recovers m q d hd = true ↔ Best q d m.val := by
  have fits : m.val < limit := m.isLt
  have best := rank_best q d hd
  rw [recovers,decide_eq_true_eq]
  constructor
  · intro eq
    rwa [eq,Nat.min_eq_left (Nat.le_of_lt fits)] at best
  · intro hit
    have r := best.unique hit
    omega

theorem recovers_value {m : Magnitude} {q d : Nat} (hd : 0 < d) :
    recovers m q d hd = true ↔ roundTicks false q d hd = .finite false m := by
  rw [recovers,decide_eq_true_eq]
  have fits : m.val < limit := m.isLt
  unfold roundTicks
  dsimp only
  split
  next l =>
    constructor
    · intro eq
      exact congrArg (finite false) (Fin.ext eq)
    · intro eq
      exact congrArg Fin.val (Number.finite.inj eq).2
  next h =>
    change ¬rank q d < limit at h
    simp; omega

/-- If a rational rounds to m, moving the input toward m without
crossing it cannot change the selected magnitude, even at endpoints. -/
theorem between {m : Magnitude} {n q d : Nat} (best : Best n d m.val)
    (closer : n ≤ q ∧ q ≤ ticks m*d ∨ ticks m*d ≤ q ∧ q ≤ n) :
    Best q d m.val := by
  refine ⟨best.1,?_⟩
  intro k hk diff
  have better := best.2 k hk diff
  change n ≤ q ∧ q ≤ grid m.val*d ∨ grid m.val*d ≤ q ∧ q ≤ n at closer
  unfold preferred distance at *
  omega

/-- The neighboring coefficients on a fixed grid. Prefer the closest,
breaking a tie by even parity. If it fails to round-trip, try the other
neighbor, since a binary64 value can have asymmetric rounding intervals. -/
def pick (m : Magnitude) (q a d : Nat) (hd : 0 < d) : Nat :=
  let first := roundEven q a
  if recovers m (first*a) d hd then first
  else if first = q/a then q/a+1 else q/a

theorem pick_neighbor (m : Magnitude) (q a d : Nat) (hd : 0 < d) :
    pick m q a d hd = q/a ∨ pick m q a d hd = q/a+1 := by
  unfold pick
  dsimp only
  split
  · unfold roundEven; dsimp only; split <;> simp
  · split <;> simp

theorem pick_hit {m : Magnitude} {q a d : Nat} (hd : 0 < d)
    (one : Best (q/a*a) d m.val ∨ Best ((q/a+1)*a) d m.val) :
    recovers m (pick m q a d hd*a) d hd := by
  have options : roundEven q a = q/a ∨ roundEven q a = q/a+1 := by
    unfold roundEven
    dsimp only
    split <;> simp
  unfold pick
  dsimp only
  split
  next good => exact good
  next no =>
    rw [recovers_iff] at no ⊢
    rcases options with low | high
    · rw [low] at no ⊢
      rw [ite_eq_left rfl]
      exact one.resolve_left no
    · rw [high] at no ⊢
      rw [ite_eq_right (by omega)]
      exact one.resolve_right no

/-- Bisect across any false-to-true transition. The consumer proves
monotonicity by characterizing the successful side of each search. -/
def boundary (test : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo+1 < hi then
    let mid := (lo + hi)/2
    if test mid then boundary test lo mid else boundary test mid hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem boundary_spec (test : Nat → Bool) (lo hi : Nat) (lt : lo < hi)
    (low : test lo = false) (high : test hi = true) :
    let j := boundary test lo hi
    lo ≤ j ∧ j < hi ∧ test j = false ∧ test (j+1) = true := by
  rw [boundary]
  split
  next room =>
    dsimp only
    split
    next pass =>
      obtain ⟨left,right,a,b⟩ := boundary_spec test lo ((lo+hi)/2) (by omega) low pass
      exact ⟨left,by omega,a,b⟩
    next fail =>
      obtain ⟨left,right,a,b⟩ :=
        boundary_spec test ((lo+hi)/2) hi (by omega) (by simpa using fail) high
      exact ⟨by omega,right,a,b⟩
  next tight =>
    exact ⟨Nat.le_refl _,lt,low,by rwa [show lo+1 = hi by omega]⟩
termination_by hi-lo
decreasing_by all_goals omega

end Ecma262.Number.Rendering.Search

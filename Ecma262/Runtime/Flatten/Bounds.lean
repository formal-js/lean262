module

public import Ecma262.Runtime.Flatten.Walk

@[expose] public section

namespace Ecma262.Runtime.Flatten
open ArrayFn Conventions
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {r : Realm} {t : ObjectId} {f : Frame} {n k : Nat}
  {h final : Heap}

theorem can_write (emit : Runs δ h (visit r t f n) final (.ok .write)) : n < 2^53 - 1 := by
  apply Nat.lt_of_not_ge
  intro high
  simp only [visit,high,↓reduceIte,Bind.bind,pure] at emit
  repeat' first
    | (rw [question_iff] at emit; rcases emit with ⟨_,_,_,emit⟩ | ⟨_,_,bad⟩)
    | contradiction
    | exact EnvironmentRecords.no_required emit
    | split at emit
    | cases emit

theorem child_depth
    (child : Runs δ h (visit r t f n) final (.ok (.descend o len d))) :
    f.depth.step = some d := by
  simp only [visit,Bind.bind,pure] at child
  repeat' first
    | (rw [question_iff] at child; rcases child with ⟨_,_,_,child⟩ | ⟨_,_,bad⟩)
    | contradiction
    | exact (EnvironmentRecords.no_required child).elim
    | split at child
    | assumption
    | cases child

/-- Successful writes advance the target counter exactly once. No
recursion depth or bound on the input graph is assumed. -/
theorem Walk.limits (run : Walk δ r t h f n final result) (ok : result = .ok k) :
    n ≤ k ∧ k ≤ max n (2^53-1) := by
  induction run generalizing k with
  | done => cases ok; omega
  | abrupt | propagate => contradiction
  | hole _ _ _ ih => exact ih ok
  | write _ emit _ ih =>
    have := can_write emit
    have := ih ok
    omega
  | descend _ _ _ _ child rest =>
    have := child rfl
    have := rest ok
    omega

theorem Walk.shallow (run : Walk δ r t h f n final result) (ok : result = .ok k)
    (zero : f.depth = .finite 0) : k ≤ n + (f.len - f.index) := by
  induction run generalizing k with
  | done => cases ok; omega
  | abrupt | propagate => contradiction
  | hole _ _ _ ih | write _ _ _ ih =>
    have := ih ok zero
    simp only [advance] at this
    omega
  | descend _ into =>
    have bad := child_depth into
    rw [zero] at bad
    contradiction

end Ecma262.Runtime.Flatten

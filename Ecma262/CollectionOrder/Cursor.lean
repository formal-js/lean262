module

public import Ecma262.CollectionKeys.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys

variable {xs : Entries α} {i : Nat} {j : Cursor} {k : Value} {v : α}

private theorem scan_end (stop : scan i xs = (none,j)) : keys xs = [] := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | some => cases stop
    | none => exact ih (i := i+1) stop

private theorem scan_hit (step : scan i xs = (some (k,v),j)) :
    ∃ d, j = .active (i+d+1) ∧ xs[d]? = some (some (k,v)) ∧
      keys xs = k :: keys (xs.drop (d+1)) := by
  induction xs generalizing i with
  | nil => cases step
  | cons x xs ih =>
    cases x with
    | some pair => cases step; exact ⟨0,rfl,rfl,rfl⟩
    | none =>
      obtain ⟨d,rfl,slot,tail⟩ := ih (i := i+1) step
      exact ⟨d+1,congrArg Cursor.active (by omega),slot,tail⟩

/-- Every successful cursor observation consumes precisely the first surviving
entry in the current suffix. This holds even if the list changed since the
previous observation. -/
theorem next_hit (step : next xs (.active i) = (some (k,v),j)) :
    ∃ n, i ≤ n ∧ j = .active (n+1) ∧ xs[n]? = some (some (k,v)) ∧
      keys (xs.drop i) = k :: keys (xs.drop (n+1)) := by
  obtain ⟨d,rfl,slot,tail⟩ := scan_hit (i := i) (xs := xs.drop i) step
  rw [List.getElem?_drop] at slot
  rw [List.drop_drop, ← Nat.add_assoc] at tail
  exact ⟨i+d,by omega,rfl,slot,tail⟩

theorem next_end (stop : next xs (.active i) = (none,j)) : keys (xs.drop i) = [] :=
  scan_end (i := i) stop

def removeIf (xs : SetData) (k : Value) (yes : Bool) : SetData :=
  if yes then (delete k xs).2 else xs

/-- The snapshot used by difference changes only at the slot just visited. -/
theorem visit {xs : SetData} {n : Nat} {before : List Value} (ok : Valid xs)
    (slot : xs[n]? = some (some (k,())))
    (eq : keys xs = before ++ k :: keys (xs.drop (n+1))) (yes : Bool) :
    let ys := removeIf xs k yes
    Valid ys ∧ ys.drop (n+1) = xs.drop (n+1) ∧
      keys ys = (before ++ if yes then [] else [k]) ++ keys (ys.drop (n+1)) := by
  cases yes
  · exact ⟨ok,rfl,by simpa [removeIf] using eq⟩
  have dropEq : (delete k xs).2.drop (n+1) = xs.drop (n+1) := by
    rw [(ok.update_slot slot ((Value.key_equivalence k k).mpr rfl) ()).2]
    exact List.drop_set_of_lt (Nat.lt_succ_self n)
  have nodup := ok.unique
  rw [eq] at nodup
  have fresh : k ∉ before := fun hk =>
    (List.nodup_append.mp nodup).2.2 k hk k (List.mem_cons_self ..) rfl
  refine ⟨ok.delete_key k,dropEq,?_⟩
  simp [removeIf,dropEq,(delete_result xs k).2,ok.canonical k (mem_of_slot slot),
    eq,List.erase_append_right _ fresh]

end Ecma262.CollectionOrder

module

public import Ecma262.Runtime.BlockExecution.Quiet
public import Ecma262.Runtime.EnvironmentRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.BlockExecution

open EnvironmentRecords (store)

/-- Unbounded availability does not require consecutive identities or
any bound on the existing environment store. -/
def Supply (h : Heap) : Prop := ∀ bound : Nat, ∃ i : EnvId, bound ≤ i.id ∧ h.envs i = none

/-- A finite reservation is enough for any one statement. -/
structure Reserved (h : Heap) (ids : List EnvId) : Prop where
  unique : ids.Nodup
  free : ∀ i ∈ ids, h.envs i = none

/-- Reachability by finitely many allocations of fresh, initially empty
block environments. All other heap components, including the complete
execution context stack and the global environment, are preserved. -/
inductive Preserved (h : Heap) : Heap → Prop
  | refl : Preserved h h
  | alloc (earlier : Preserved h mid) (free : mid.envs i = none) (parent : Option EnvId) :
      Preserved h (store mid i (.declarative (.create parent)))

variable {h mid final : Heap} {i : EnvId} {ids : List EnvId}

theorem Supply.reserve (supply : Supply h) (n : Nat) :
    ∃ ids, ids.length = n ∧ Reserved h ids := by
  suffices ∀ bound : Nat, ∃ ids, ids.length = n ∧ Reserved h ids ∧
      ∀ i ∈ ids, bound ≤ i.id by
    obtain ⟨ids,size,free,_⟩ := this 0
    exact ⟨ids,size,free⟩
  induction n with
  | zero => exact fun _ => ⟨[],rfl,⟨by simp,by simp⟩,by simp⟩
  | succ n ih =>
    intro bound
    obtain ⟨i,above,fresh⟩ := supply bound
    obtain ⟨ids,size,reserved,later⟩ := ih (i.id + 1)
    refine ⟨i :: ids,by simp [size],⟨List.nodup_cons.mpr ⟨?_,reserved.unique⟩,?_⟩,?_⟩
    · exact fun mem => Nat.not_succ_le_self _ (later i mem)
    · simp only [List.forall_mem_cons]; exact ⟨fresh,reserved.free⟩
    · rw [List.forall_mem_cons]
      exact ⟨above,fun j mem => Nat.le_trans above (Nat.le_of_succ_le (later j mem))⟩

theorem Reserved.reframe (held : Reserved h ids) (stack : ContextStack) :
    Reserved {h with contexts := stack} ids := ⟨held.unique,held.free⟩

theorem Reserved.tail (held : Reserved h (i :: ids)) (parent : Option EnvId) :
    Reserved (store h i (.declarative (.create parent))) ids := by
  obtain ⟨disjoint,rest⟩ := List.nodup_cons.mp held.unique
  refine ⟨rest,fun j mem => ?_⟩
  have different : j ≠ i := by rintro rfl; contradiction
  rw [EnvironmentRecords.elsewhere different]
  exact held.free j (.tail _ mem)

theorem Preserved.trans (left : Preserved h mid) (right : Preserved mid final) :
    Preserved h final := by
  induction right with
  | refl => exact left
  | alloc _ fresh outer ih => exact .alloc ih fresh outer

theorem Preserved.unchanged (steps : Preserved h final) : final = {h with envs := final.envs, envsBounded := final.envsBounded} := by
  induction steps with
  | refl => rfl
  | @alloc mid i _ fresh outer ih =>
    exact congrArg (fun m => store m i (.declarative (.create outer))) ih

theorem Preserved.contexts (steps : Preserved h final) : final.contexts = h.contexts :=
  by have same := congrArg Heap.contexts steps.unchanged; exact same

theorem Preserved.old (steps : Preserved h final) (found : h.envs i = some e) :
    final.envs i = some e := by
  induction steps with
  | refl => exact found
  | @alloc mid j _ vacant parent ih =>
    have different : i ≠ j := by rintro rfl; rw [vacant] at ih; contradiction
    rw [EnvironmentRecords.elsewhere different]; exact ih

theorem Preserved.created (steps : Preserved h final) (vacant : h.envs i = none)
    (found : final.envs i = some e) : ∃ parent, e = .declarative (.create parent) := by
  induction steps with
  | refl => rw [vacant] at found; contradiction
  | @alloc mid j _ _ parent ih =>
    by_cases same : i = j
    · subst j; rw [EnvironmentRecords.at_store] at found
      exact ⟨parent,(Option.some.inj found).symm⟩
    · rw [EnvironmentRecords.elsewhere same] at found
      exact ih found

theorem Preserved.reframe (steps : Preserved h final) (stack : ContextStack) :
    Preserved {h with contexts := stack} {final with contexts := stack} := by
  induction steps with
  | refl => exact .refl
  | alloc _ fresh outer ih => exact .alloc ih fresh outer

theorem Preserved.supply (steps : Preserved h final) (available : Supply h) : Supply final := by
  induction steps with
  | refl => exact available
  | @alloc mid j _ _ parent ih =>
    intro bound
    obtain ⟨i,above,fresh⟩ := ih (bound + j.id + 1)
    have different : i ≠ j := by rintro rfl; omega
    exact ⟨i,by omega,by rw [EnvironmentRecords.elsewhere different]; exact fresh⟩

end Ecma262.Runtime.BlockExecution

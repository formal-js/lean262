module

public import Ecma262.CollectionOrder.Keys

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys

/-- Only membership of the current key matters, so unrelated changes to the
receiver are compatible with the ordinary fixed-set ordering theorem. -/
def Stable (xs : SetData) (events : Events) : Prop :=
  ∀ e ∈ events, setHas e.2 e.1 = setHas xs e.1

variable {xs : SetData} {events : Events}

theorem accepted_stable (same : Stable xs events) :
    accepted events = (incoming events).filter (keys xs).contains := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp same
    have hit : setHas xs e.1 = (keys xs).contains (canon e.1) := by
      apply Bool.eq_iff_iff.mpr
      simp [set_has,has_iff]
    specialize ih rest
    cases test : (keys xs).contains (canon e.1) <;>
      simp only [accepted,incoming,List.filterMap_cons,List.map_cons,List.filter_cons,here,hit,
        test, Bool.false_eq_true,ite_false,ite_true] at ih ⊢ <;> rw [ih]

private theorem symmetric_split (same : Stable xs events)
    {old new : List Value} (unique : old.Nodup)
    (inside : ∀ k ∈ old, k ∈ keys xs) (outside : ∀ k ∈ new, k ∉ keys xs) :
    symmetric (old ++ new) events =
      (old.filter fun k => !(incoming events).contains k) ++
      extend new ((incoming events).filter fun k => !(keys xs).contains k) := by
  induction events generalizing old new with
  | nil =>
    have all : old.filter (fun _ => true) = old := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [symmetric,incoming,all]
  | cons e events ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp same
    let k := canon e.1
    change symmetric (if setHas e.2 e.1 then (old ++ new).erase k
      else extend (old ++ new) [k]) events =
        (old.filter fun x => !(k :: incoming events).contains x) ++
        extend new ((k :: incoming events).filter fun x => !(keys xs).contains x)
    rw [here,set_has]
    by_cases mem : k ∈ keys xs
    · have present : has xs e.1 = true := has_iff.mpr mem
      have miss : k ∉ new := fun h => outside k h mem
      have split : (old ++ new).erase k = old.erase k ++ new := by
        by_cases existsKey : k ∈ old
        · exact List.erase_append_left _ existsKey
        simp [List.erase_append_right _ existsKey,List.erase_of_not_mem miss,
          List.erase_of_not_mem existsKey]
      rw [ite_eq_left present,split,ih rest (unique.erase k)
        (fun x h => inside x (List.mem_of_mem_erase h)) outside,unique.erase_eq_filter]
      simp [mem,List.filter_filter,bne,Bool.beq_eq_decide_eq,Bool.and_comm]
    · have absent : ¬has xs e.1 = true := fun h => mem (has_iff.mp h)
      have miss : k ∉ old := fun h => mem (inside k h)
      let more := if k ∈ new then new else new ++ [k]
      have fresh : ∀ x ∈ more, x ∉ keys xs := by
        intro x hx
        unfold more at hx
        split at hx
        · exact outside x hx
        simp at hx
        rcases hx with h|rfl
        · exact outside _ h
        · exact mem
      have split : extend (old ++ new) [k] = old ++ more := by
        by_cases found : k ∈ new <;> simp [extend_cons,more,miss,found]
      have drop : (old.filter fun x => !(k :: incoming events).contains x) =
          (old.filter fun x => !(incoming events).contains x) := by
        have erased := unique.erase_eq_filter k
        rw [List.erase_of_not_mem miss] at erased
        conv => rhs; arg 2; rw [erased]
        simp [List.filter_filter,bne,Bool.beq_eq_decide_eq,Bool.and_comm]
      rw [ite_eq_right absent,split,ih rest unique inside fresh,drop]
      simp [mem,extend_cons,more]

/-- Original-only keys keep receiver order; other-only keys come next in
first occurrence order. Repeated keys in the iterator are permitted. -/
theorem symmetric_stable (ok : Valid xs) (same : Stable xs events) :
    symmetric (keys xs) events =
      ((keys xs).filter fun k => !(incoming events).contains k) ++
      ((incoming events).filter fun k => !(keys xs).contains k).eraseDups := by
  simpa using symmetric_split (new := []) same ok.unique (fun _ h => h) (by simp)

end Ecma262.CollectionOrder

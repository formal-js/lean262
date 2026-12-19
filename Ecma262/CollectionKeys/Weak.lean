module

public import Ecma262.CollectionKeys.Sets
public import Ecma262.Runtime.Identity
public import Ecma262.Runtime.WeakProcessing

@[expose] public section

namespace Ecma262.CollectionKeys
open Collections Ecma262.Runtime WeakProcessing

/-- Every live entry is an admissible WeakMap key or WeakSet member
in the current global symbol registry. -/
structure Weak (h : Heap) (xs : Entries α) : Prop extends Valid xs where
  language : ∀ k ∈ keys xs, Identity.language h k = true

variable {α : Type} {h : Heap} {xs : Entries α} {k l : Value} {v : α}

theorem eligible_canon (eligible : Identity.language h k = true) : canon k = k := by
  cases k <;> first | rfl | contradiction

theorem Weak.nil (h : Heap) : Weak h ([] : Entries α) := ⟨Valid.nil,by simp⟩

theorem Weak.at_heap (ok : Weak h xs) {f : Heap} (registry : f.registry = h.registry) :
    Weak f xs := by
  refine ⟨ok.toValid,?_⟩
  intro u mem
  have language := ok.language _ mem
  cases u <;> simp_all only [Identity.language,Identity.registered]

theorem Weak.insert (ok : Weak h xs) (eligible : Identity.language h k = true)
    (v : α) : Weak h (put k v xs) := by
  refine ⟨ok.toValid.put_key _ _,?_⟩
  intro u mem
  rw [keys_put] at mem
  split at mem
  · exact ok.language u mem
  rcases List.mem_append.mp mem with old|new
  · exact ok.language u old
  rw [List.mem_singleton.mp new,eligible_canon eligible]
  exact eligible

theorem Weak.erase (ok : Weak h xs) (k : Value) : Weak h (delete k xs).2 := by
  refine ⟨ok.toValid.delete_key _,?_⟩
  intro u mem
  rw [(delete_result _ _).2] at mem
  exact ok.language u (List.erase_sublist.subset mem)

theorem Weak.append (ok : Weak h xs) (eligible : Identity.language h k = true)
    (miss : lookup k xs = none) (v : α) : Weak h (xs ++ [some (k,v)]) := by
  have update := ok.insert eligible v
  rw [put_miss miss,eligible_canon eligible] at update
  exact update

theorem Weak.sameValue (ok : Weak h xs) (eligible : Identity.language h k = true) :
    lookup k xs = some v ↔ ∃ u, some (u,v) ∈ xs ∧ Value.sameValue u k = true := by
  rw [ok.toValid.lookup_iff,eligible_canon eligible]
  simp [Value.sameValue]

theorem Weak.unavailable (ok : Weak h xs) (bad : Identity.language h k = false) :
    lookup k xs = none := by
  rw [absent_iff]
  intro member
  have admitted := ok.language _ member
  cases k <;> first | contradiction | exact Bool.false_ne_true (bad.symm.trans admitted)

/-- The sweep never moves an entry, restores a hole or changes the
value of another key. It acts as list filtering only after projection
onto the live keys. -/
theorem keys_sweep (removed : Targets) (xs : Entries α) :
    keys (clearEntries removed xs) = (keys xs).filter (fun u => !removed.contains u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨k,v⟩
    · exact ih
    by_cases lost : k ∈ removed <;>
      simp [clearEntries,Option.filter,lost] at ih ⊢ <;> exact ih

theorem Weak.sweep (ok : Weak h xs) (removed : Targets) :
    Weak h (clearEntries removed xs) := by
  have sub : (keys (clearEntries removed xs)).Sublist (keys xs) := by
    rw [keys_sweep]; exact List.filter_sublist
  exact ⟨⟨ok.unique.sublist sub,fun _ mem => ok.canonical _ (sub.subset mem)⟩,
    fun _ mem => ok.language _ (sub.subset mem)⟩

theorem Weak.lookup_sweep (ok : Weak h xs) (removed : Targets) (k : Value) :
    lookup k (clearEntries removed xs) =
      if k ∈ removed then none else lookup k xs := by
  cases eligible : Identity.language h k with
  | false =>
    rw [(ok.sweep removed).unavailable eligible,ok.unavailable eligible]; simp
  | true =>
    have eq := eligible_canon eligible
    induction xs with
    | nil => simp [lookup,clearEntries]
    | cons x xs ih =>
      have tail : Weak h xs := by
        refine ⟨ok.toValid.tail,fun z mem => ok.language z ?_⟩
        rcases x with _|⟨_,_⟩
        · exact mem
        · exact .tail _ mem
      specialize ih tail
      rcases x with _|⟨u,v⟩
      · exact ih
      by_cases same : u = k
      · subst u
        have miss : lookup k xs = none :=
          absent_iff.mpr (eq.symm ▸ (List.nodup_cons.mp ok.unique).1)
        by_cases lost : k ∈ removed <;>
          simp [clearEntries,lookup,Option.filter,lost,eq,miss] at ih ⊢
        exact ih
      by_cases lost : u ∈ removed <;>
        simp [clearEntries,Option.filter,lost,lookup,eq,same] at ih ⊢ <;> exact ih

end Ecma262.CollectionKeys

module

public import Ecma262.CollectionCost.IndexUpdates
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakProcessing

abbrev Targets := List Value

def clearEntries (xs : Targets) (entries : Collections.Entries α) : Collections.Entries α :=
  entries.map fun entry => entry.filter fun (k,_) => !xs.contains k

end Ecma262.Runtime.WeakProcessing

namespace Ecma262.CollectionCost.Index
open Collections Ecma262.Runtime.WeakProcessing Std
variable {α : Type} {t : Index α} {xs : Entries α}

/-- The external weak processing step supplies the keys to reclaim.
The index drops whole raw buckets. It need not scan unrelated slots. -/
def reclaim (t : Index α) : Targets → Index α
  | [] => t
  | q :: qs => reclaim ⟨t.table.erase q,t.next⟩ qs

private theorem reclaimed (removed : Targets) (t : Index α) (q : Value) :
    (t.reclaim removed).table[q]? = if q ∈ removed then none else t.table[q]? := by
  induction removed generalizing t with
  | nil => simp [reclaim]
  | cons k ks ih =>
    by_cases same : k = q
    · subst k; simp [reclaim,ih]
    · simp [reclaim,ih,TreeMap.getElem?_erase,same,Ne.symm same]

private theorem next_reclaimed (removed : Targets) (t : Index α) :
    (t.reclaim removed).next = t.next := by
  induction removed generalizing t with
  | nil => rfl
  | cons k ks ih => exact ih ⟨t.table.erase k,t.next⟩

private theorem slots_reclaimed (xs : Entries α) (q : Value) (i : Nat) (removed : Targets) :
    slots q i (clearEntries removed xs) = if q ∈ removed then [] else slots q i xs := by
  induction xs generalizing i with
  | nil => simp [clearEntries,slots]
  | cons a xs ih =>
    rcases a with _|⟨k,v⟩
    · exact ih (i+1)
    change slots q i ((Option.filter (fun p : Value × α => !removed.contains p.1) (some (k,v))) ::
      clearEntries removed xs) = _
    by_cases same : k = q
    · subst k; by_cases lost : q ∈ removed <;> simp [Option.filter,lost,slots,ih]
    · by_cases lost : k ∈ removed <;> simp [Option.filter,lost,slots,ih,same]

theorem Agrees.reclaim (ok : t.Agrees xs) (removed : Targets) :
    (t.reclaim removed).Agrees (clearEntries removed xs) := by
  constructor
  · rw [next_reclaimed,ok.length]; simp [clearEntries]
  · intro q
    rw [reclaimed,slots_reclaimed]
    split
    · rfl
    · exact ok.stored q

end Ecma262.CollectionCost.Index

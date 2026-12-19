module

public import Ecma262.CollectionCost.Reclamation
public import Ecma262.CollectionCost.StorageOps
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Store

def sweep (s : Store α) (keys : Runtime.WeakProcessing.Targets) : Store α :=
  checked _ (s.valid.reclaim keys)

theorem sweep_eq (s : Store α) (keys : Runtime.WeakProcessing.Targets) :
    (s.sweep keys).view = Runtime.WeakProcessing.clearEntries keys s.view :=
  (s.valid.reclaim keys).restore

end Ecma262.CollectionCost.Store

namespace Ecma262.CollectionCost
open Runtime.WeakProcessing Std Collections
variable {α : Type}

namespace Ordered

/-- Find the original positions by following exactly the requested buckets.
A duplicate target or duplicate entry is harmless. -/
def removed (t : Index α) (keys : Targets) : List (Nat × α) :=
  keys.flatMap (fun k => Index.unpack t.table[k]?)

private theorem removed_at (s : Ordered α) (keys : Targets) (i : Nat) (v : α) :
    (i,v) ∈ removed s.index keys ↔ ∃ k ∈ keys, s.view[i]? = some (some (k,v)) := by
  simp only [removed,List.mem_flatMap,s.valid.stored,Index.slots_member,Nat.zero_add,
    exists_eq_left']
  rfl

def discard (p : Positions α) (entry : Nat × α) := p.erase entry.1

private theorem discarded (items : List (Nat × α)) (p : Positions α) (i : Nat) :
    (items.foldl discard p)[i]? =
      if i ∈ items.map Prod.fst then none else p[i]? := by
  induction items generalizing p with
  | nil => simp
  | cons a items ih =>
    obtain ⟨j,w⟩ := a
    by_cases h : j = i
    · subst j; simp [ih,discard]
    · simp only [List.map_cons,List.mem_cons,Ne.symm h,false_or]
      simp [ih,discard,TreeMap.getElem?_erase,h]

theorem sweep_layout (s : Ordered α) (keys : Targets) :
    Layout ((removed s.index keys).foldl discard s.positions) (s.toStore.sweep keys).view := by
  intro i
  rw [discarded,s.layout,Store.sweep_eq]
  have hit : i ∈ (removed s.index keys).map Prod.fst ↔
      ∃ v, ∃ k ∈ keys, s.view[i]? = some (some (k,v)) := by
    simp only [List.mem_map,Prod.exists,removed_at]
    simp
  simp only [clearEntries,List.getElem?_map]
  rcases e : s.view[i]? with _|(_|⟨q,w⟩) <;> simp [e] at hit
  · simp [hit]
  · simp [hit]
  · have eq : (∃ v k, k ∈ keys ∧ q = k ∧ w = v) ↔ q ∈ keys := by
      constructor
      · rintro ⟨_,_,mem,rfl,rfl⟩; exact mem
      · exact fun mem => ⟨w,q,mem,rfl,rfl⟩
    by_cases mem : q ∈ keys <;> simp [hit.trans eq,mem,Option.filter]

def sweep (s : Ordered α) (keys : Targets) : Ordered α :=
  let p := (removed s.index keys).foldl discard s.positions
  have layout := sweep_layout s keys
  ⟨⟨s.toStore.sweep keys,p.size,layout.size_eq⟩,p,layout⟩

theorem sweep_eq (s : Ordered α) (keys : Targets) :
    (s.sweep keys).view = clearEntries keys s.view := s.toStore.sweep_eq keys

end Ordered

def Storage.reclaim (s : Storage α) (keys : Targets) : Storage α :=
  use (fun t => store (t.sweep keys)) (fun xs => load (clearEntries keys xs))
    (fun t => ext (t.sweep_eq keys)) s

theorem Storage.reclaim_eq (s : Storage α) (keys : Targets) :
    s.reclaim keys = load (clearEntries keys s.view) := use_eq ..

end Ecma262.CollectionCost

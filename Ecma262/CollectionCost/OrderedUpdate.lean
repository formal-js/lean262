module

public import Ecma262.CollectionCost.OrderedPatch
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections CollectionKeys Std

variable {α : Type}

theorem indexed (s : Ordered α) : s.index.Agrees s.view := s.valid

/-- Even on a non-unique input, only the first matching slot changes. -/
theorem first_update {k : Value} {xs : Entries α} {i : Nat} {u : α}
    (hit : Index.First xs (canon k) i u) (v : α) :
    Collections.put k v xs = xs.set i (some (canon k,v)) ∧
      Collections.delete k xs = (true,xs.set i none) := by
  induction xs generalizing i with
  | nil => cases hit.1
  | cons a xs ih =>
    cases i with
    | zero =>
      have eq : a = some (canon k,u) := Option.some.inj hit.1
      subst a
      simp [Collections.put,Collections.delete]
    | succ i =>
      have rest := ih (i := i) ⟨hit.1,fun j lt => hit.2 (j+1) (by omega)⟩
      rcases a with _|⟨q,w⟩
      · simp [Collections.put,Collections.delete,rest.1,rest.2]
      have other : q ≠ canon k := fun eq => hit.2 0 (by omega) w (by rw [eq]; rfl)
      simp [Collections.put,Collections.delete,other,rest.1,rest.2]

/-- Slot of the first existing key, or the next append position. -/
def location (endSlot : Nat) (old : Option (Nat × α)) :=
  (old.map Prod.fst).getD endSlot

private theorem updateLayout (s : Ordered α) (k : Value) (v : α) :
    Layout (patch s.positions (location s.index.next (s.index.access k).2)
      (some (canon k,v))).2 (Collections.put k v s.view) := by
  cases seen : (s.index.access k).2 with
  | none =>
    have miss : lookup k s.view = none := by rw [← s.indexed.value,seen]; rfl
    rw [put_miss miss,s.indexed.length]
    exact s.layout.append _
  | some x =>
    obtain ⟨i,u⟩ := x
    have hit := s.indexed.first.mp seen
    rw [(first_update hit v).1]
    exact s.layout.patch_at (List.getElem?_eq_some_iff.mp hit.1).choose _

private theorem removeLayout (s : Ordered α) (k : Value) :
    Layout (patch s.positions (location s.index.next (s.index.access k).2)
      none).2 (Collections.delete k s.view).2 := by
  cases seen : (s.index.access k).2 with
  | none =>
    have miss : lookup k s.view = none := by rw [← s.indexed.value,seen]; rfl
    rw [delete_miss miss,s.indexed.length]
    intro j
    simp only [patch_eq,TreeMap.getElem?_alter,Nat.compare_eq_eq,s.layout j]
    by_cases same : s.view.length = j
    · subst j; simp [location]
    · simp [location,same]
  | some x =>
    obtain ⟨i,u⟩ := x
    have hit := s.indexed.first.mp seen
    rw [(first_update hit u).2]
    exact s.layout.patch_at (List.getElem?_eq_some_iff.mp hit.1).choose _

/-- Reuse the old bucket returned by the keyed edit, rather than
looking up the original slot on a second traversal. -/
def update (s : Ordered α) (k : Value) (v : α) : Nat × Ordered α :=
  let p := Index.alter s.index.table (canon k) (Index.replace s.index.next v)
  let i := location s.index.next (p.1.2.map Prod.fst)
  let slot := patch s.positions i (some (canon k,v))
  let idx : Index α := ⟨p.2,if p.1.2.isSome then s.index.next else s.index.next+1⟩
  let base := Store.checked idx (s.indexed.put k v)
  let counted : Counted α := ⟨base,s.live + (idx.next - s.index.next),(s.toCounted.put k v).count⟩
  (p.1.1+slot.1,⟨counted,slot.2,by
    change Layout (patch _ (location _ ((Index.alter _ _ _).1.2.map Prod.fst)) _).2
      (s.toStore.put k v).view
    rw [Index.alter_read,Store.put_eq]
    exact updateLayout s k v⟩)

def erase (s : Ordered α) (k : Value) : Nat × Bool × Ordered α :=
  let p := Index.alter s.index.table (canon k) Index.pop
  let i := location s.index.next (p.1.2.map Prod.fst)
  let slot := patch s.positions i none
  let idx : Index α := ⟨p.2,s.index.next⟩
  let base := Store.checked idx (s.indexed.delete k).2
  let found := p.1.2.isSome
  let counted : Counted α := ⟨base,if found then s.live-1 else s.live,(s.toCounted.remove k).2.count⟩
  (p.1.1+slot.1,found,⟨counted,slot.2,by
    change Layout (patch _ (location _ ((Index.alter _ _ _).1.2.map Prod.fst)) _).2
      (s.toStore.remove k).2.view
    rw [Index.alter_read,show (s.toStore.remove k).2.view = (Collections.delete k s.view).2
      from congrArg Prod.snd (s.toStore.remove_eq k)]
    exact removeLayout s k⟩)

def put (s : Ordered α) (k : Value) (v : α) := (s.update k v).2

def remove (s : Ordered α) (k : Value) := (s.erase k).2

def clear (s : Ordered α) : Ordered α :=
  ⟨s.toCounted.clear,∅,by
    change Layout ∅ s.eraseAll.view
    rw [Store.eraseAll_eq]
    intro i
    simp [Collections.clear,List.getElem?_map]
    cases s.view[i]? <;> rfl⟩

theorem counted_put (s : Ordered α) (k : Value) (v : α) :
    (s.put k v).toCounted = s.toCounted.put k v := rfl

theorem counted_remove (s : Ordered α) (k : Value) :
    ((s.remove k).1,(s.remove k).2.toCounted) = s.toCounted.remove k := rfl

theorem counted_clear (s : Ordered α) :
    s.clear.toCounted = s.toCounted.clear := rfl

theorem put_eq (s : Ordered α) (k : Value) (v : α) :
    (s.put k v).view = Collections.put k v s.view := s.toStore.put_eq k v

theorem add_eq (s : Ordered Unit) (k : Value) :
    (s.put k ()).view = setAdd s.view k := s.toStore.add_eq k

theorem remove_eq (s : Ordered α) (k : Value) :
    ((s.remove k).1,(s.remove k).2.view) = Collections.delete k s.view :=
  s.toStore.remove_eq k

theorem clear_eq (s : Ordered α) : s.clear.view = Collections.clear s.view :=
  s.toStore.eraseAll_eq

end Ecma262.CollectionCost.Ordered

module

public import Ecma262.CollectionKeys.Slots
public import Ecma262.CollectionCost.Store

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost
open Collections

/-- An additional live count for Map and Set. In particular, size is
constant time even when the iteration positions contain many holes. -/
structure Counted (α : Type) extends Store α where
  live : Nat
  count : live = size toStore.view

namespace Counted
variable {α : Type}

def ofEntries (xs : Entries α) : Counted α :=
  ⟨Store.ofEntries xs,size xs,by rw [Store.view_ofEntries]⟩

def clear (s : Counted α) : Counted α :=
  ⟨s.eraseAll,0,by rw [Store.eraseAll_eq,CollectionKeys.size_clear]⟩

def remove (s : Counted α) (k : Value) : Bool × Counted α :=
  let op := s.toStore.remove k
  let found := op.1
  let after := op.2
  (found,⟨after,if found then s.live - 1 else s.live,by
    have eq := s.toStore.remove_eq k
    have left : found = (delete k s.view).1 := congrArg Prod.fst eq
    have right : after.view = (delete k s.view).2 := congrArg Prod.snd eq
    simp only [s.count,right,left,
      CollectionKeys.size_delete,(CollectionKeys.delete_result _ _).1]⟩)

theorem put_count (s : Counted α) (t : Store α) (k : Value) (v : α)
    (eq : t.view = Collections.put k v s.view) :
    s.live + (t.index.next - s.index.next) = size t.view := by
  have a : t.index.next = t.view.length := t.valid.length
  have b : s.index.next = s.view.length := s.valid.length
  rw [a,b,s.count,eq,Ecma262.CollectionCost.Index.put_length,CollectionKeys.size_put]
  split <;> omega

def put (s : Counted α) (k : Value) (v : α) : Counted α :=
  let t := s.toStore.put k v
  ⟨t,s.live + (t.index.next - s.index.next),put_count s t k v (s.toStore.put_eq k v)⟩

def reserve (s : Counted Value) (k v : Value) : Value × Counted Value :=
  let op := s.toStore.reserve k v
  let result := op.1
  let t := op.2
  (result,⟨t,s.live + (t.index.next - s.index.next),by
    have eq : t.view = (getOrInsert s.view k v).2 := congrArg Prod.snd (s.toStore.reserve_eq k v)
    cases present : lookup k s.view with
    | some w =>
      simp [getOrInsert,present] at eq
      have a : t.index.next = t.view.length := t.valid.length
      have b : s.index.next = s.view.length := s.valid.length
      rw [a,b,eq,s.count]; simp
    | none =>
      apply put_count s t k v
      rw [eq,CollectionKeys.put_miss present]
      simp [getOrInsert,present]⟩)

end Counted
end Ecma262.CollectionCost

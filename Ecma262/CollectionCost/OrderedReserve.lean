module

public import Ecma262.CollectionCost.OrderedUpdate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections CollectionKeys

private def extend (s : Ordered Value) (k v : Value) (len : Nat) : Nat × Positions Value :=
  if len = s.index.next then (0,s.positions)
  else patch s.positions s.index.next (some (canon k,v))

private theorem extend_layout (s : Ordered Value) (k v : Value) :
    Layout (extend s k v (s.index.getOrInsert k v).2.2.next).2 (getOrInsert s.view k v).2 := by
  have len := (s.indexed.getOrInsert k v).2.length
  rw [len,extend,s.indexed.length]
  cases seen : lookup k s.view with
  | some w => simpa [getOrInsert,seen] using s.layout
  | none =>
    simpa [getOrInsert,seen] using s.layout.append (canon k,v)

/-- An existing key leaves the position index unchanged. On a miss,
the keyed result has grown by one and only the appended slot is new. -/
def insert (s : Ordered Value) (k v : Value) : Nat × Value × Ordered Value :=
  let op := s.index.getOrInsert k v
  let slot := extend s k v op.2.2.next
  let base := Store.checked op.2.2 (s.indexed.getOrInsert k v).2
  let counted : Counted Value :=
    ⟨base,s.live + (op.2.2.next - s.index.next),(s.toCounted.reserve k v).2.count⟩
  (op.1+slot.1,op.2.1,⟨counted,slot.2,by
    change Layout _ (Store.checked _ (s.indexed.getOrInsert k v).2).view
    rw [Store.view_checked]
    exact extend_layout s k v⟩)

def reserve (s : Ordered Value) (k v : Value) := (s.insert k v).2

theorem counted_reserve (s : Ordered Value) (k v : Value) :
    ((s.reserve k v).1,(s.reserve k v).2.toCounted) = s.toCounted.reserve k v := rfl

theorem reserve_eq (s : Ordered Value) (k v : Value) :
    ((s.reserve k v).1,(s.reserve k v).2.view) = getOrInsert s.view k v :=
  s.toStore.reserve_eq k v

variable {α : Type}

theorem access_bound (s : Ordered α) (k : Value) :
    (s.index.access k).1 ≤ Index.ceiling s.live := by
  rw [s.count]; exact s.indexed.bound k

theorem update_bound (s : Ordered α) (k : Value) (v : α) :
    (s.update k v).1 ≤ 2 * Index.ceiling s.live := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (s.index.put_count k v)) (s.access_bound k))
    (s.patch_bound _ _)

theorem erase_bound (s : Ordered α) (k : Value) :
    (s.erase k).1 ≤ 2 * Index.ceiling s.live := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (s.index.delete_count k)) (s.access_bound k))
    (s.patch_bound _ _)

theorem insert_bound (s : Ordered Value) (k v : Value) :
    (s.insert k v).1 ≤ 2 * Index.ceiling s.live := by
  rw [Nat.two_mul]
  have extra : (extend s k v (s.index.getOrInsert k v).2.2.next).1 ≤ Index.ceiling s.live := by
    unfold extend
    split
    · exact Nat.zero_le _
    · exact s.patch_bound _ _
  exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (s.index.insert_count k v)) (s.access_bound k)) extra

/-- A common asymptotic bound for all point edits and cursor advances.
Only comparisons with keys or slot numbers are counted. -/
theorem double_small : Small (fun n => 2 * Index.ceiling n) := by
  intro k hk
  obtain ⟨b,h⟩ := Index.ceiling_small (2*k) (by omega)
  refine ⟨b,fun n hn => ?_⟩
  change 2 * Index.ceiling n * k < n
  rw [Nat.mul_comm 2 (Index.ceiling n),Nat.mul_assoc]
  exact h n hn

end Ecma262.CollectionCost.Ordered

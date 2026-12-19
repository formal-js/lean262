module

public import Ecma262.CollectionCost.GroupingCostInput

@[expose] public section

namespace Ecma262.CollectionCost.GroupingCost
open Collections Grouping

/-- Rows here are final (key, array object) pairs in first-occurrence
order. The cost and the tree come from the same append operation. -/
def writeAll (s : Ordered Value) : Rows → Nat × Ordered Value
  | [] => (0,s)
  | (k,v)::rest =>
    let one := Grouping.append s k v
    let more := writeAll one.2 rest
    (one.1 + more.1,more.2)

def publishAll (pairs : Rows) := writeAll (start Value) pairs

theorem erase_write (s : Ordered Value) (k v : Value) :
    Storage.store (Grouping.append s k v).2 = appendRecord (Storage.store s) k v := rfl

theorem erase_all (s : Ordered Value) (pairs : Rows) :
    Storage.store (writeAll s pairs).2 =
      pairs.foldl (fun t row => appendRecord t row.1 row.2) (Storage.store s) := by
  induction pairs generalizing s with
  | nil => rfl
  | cons kv rest ih => obtain ⟨k,v⟩ := kv; rw [writeAll,ih,List.foldl_cons,erase_write]

theorem written (s : Ordered Value) (pairs : Rows) :
    (writeAll s pairs).2.view = s.view ++ pairs.map some := by
  induction pairs generalizing s with
  | nil => simp [writeAll]
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    simp only [writeAll,ih,append_view,List.append_assoc,List.singleton_append,List.map_cons]

theorem published_view (pairs : Rows) : (publishAll pairs).2.view = pairs.map some := by
  rw [publishAll,written,start_view,List.nil_append]

/-- Even the unconditionally appending implementation never executes
the duplicate-bucket list append branch on a correctly constructed map. -/
inductive FreshWrites : Ordered Value → Rows → Prop where
  | nil : FreshWrites s []
  | cons {s : Ordered Value} {k v : Value} {rest : Rows}
      (empty : (Index.alter s.index.table k (push s.index.next v)).1.2 = none)
      (later : FreshWrites (Grouping.append s k v).2 rest) :
      FreshWrites s ((k,v)::rest)

theorem fresh_writes (s : Ordered Value) (pairs : Rows)
    (valid : CollectionKeys.Valid (s.view ++ pairs.map some)) : FreshWrites s pairs := by
  induction pairs generalizing s with
  | nil => exact .nil
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    have good := valid.unique
    rw [List.map_cons,CollectionKeys.keys_append,CollectionKeys.keys_cons] at good
    have absent : k ∉ CollectionKeys.keys s.view := fun mem =>
      (List.nodup_append.mp good).2.2 k mem k List.mem_cons_self rfl
    have can := valid.canonical k (by simp)
    have miss : lookup k s.view = none := by
      cases hit : lookup k s.view with
      | none => rfl
      | some val =>
        have ok : CollectionKeys.Valid s.view :=
          ⟨(List.nodup_append.mp good).1,fun j hj => valid.canonical j (by simp [hj])⟩
        have mem := ok.lookup_iff.mp hit
        rw [can] at mem
        exact False.elim (absent (CollectionKeys.mem_keys.mpr ⟨val,mem⟩))
    constructor
    · rw [← s.indexed.value,Index.access,can] at miss
      rw [Index.alter_read]
      cases eq : (Index.visit k s.index.table.inner.inner).2 with
      | none => rfl
      | some val => simp [eq] at miss
    · apply ih
      rw [append_view,List.append_assoc,List.singleton_append]
      exact valid

theorem write_cost (s : Ordered Value) (pairs : Rows)
    (can : ∀ k ∈ pairs.map Prod.fst, canon k = k) :
    (writeAll s pairs).1 ≤ pairs.length * (2 * Index.ceiling (s.live + pairs.length)) := by
  induction pairs generalizing s with
  | nil => simp [writeAll]
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    have one := append_bound s k v (can k (by simp))
    have upper := Nat.le_trans one (Nat.mul_le_mul_left 2
      (ceiling_mono (Nat.le_add_right s.live (rest.length+1))))
    have next := ih (Grouping.append s k v).2 (fun j hj => can j (by simp [hj]))
    have grows : (Grouping.append s k v).2.live = s.live + 1 := rfl
    rw [grows,show s.live + 1 + rest.length = s.live + (rest.length+1) by omega] at next
    rw [writeAll,List.length_cons,Nat.succ_mul rest.length,Nat.add_comm (_ * _)]
    exact Nat.add_le_add upper next

theorem pair_keys (pairs : Rows) : CollectionKeys.keys (pairs.map some) = pairs.map Prod.fst := by
  induction pairs with
  | nil => rfl
  | cons kv _ ih => exact congrArg (kv.1 :: ·) ih

/-- A complete schedule is an input trace paired with the output writes
in precisely its first-seen key order. No cost is assigned to the proof
field or to the specification-level calculation of eraseDups. -/
structure Schedule where
  rows : Rows
  pairs : Rows
  aligned : pairs.map Prod.fst = order rows

namespace Schedule

def size (s : Schedule) := s.pairs.length

def comparisons (s : Schedule) := (gather s.rows).1 + (publishAll s.pairs).1

theorem count (s : Schedule) : s.size = (order s.rows).length := by
  rw [← s.aligned,List.length_map]; rfl

theorem output_valid (s : Schedule) : CollectionKeys.Valid (s.pairs.map some) := by
  constructor
  · rw [pair_keys,s.aligned]; exact (order_ok s.rows).1
  · rw [pair_keys,s.aligned]; exact (order_ok s.rows).2

theorem fresh (s : Schedule) : FreshWrites (start Value) s.pairs :=
  fresh_writes _ _ (by rw [start_view,List.nil_append]; exact s.output_valid)

theorem output_cost (s : Schedule) : (publishAll s.pairs).1 ≤ s.size * (2 * Index.ceiling s.size) := by
  have cap := write_cost (start Value) s.pairs (by rw [s.aligned]; exact (order_ok s.rows).2)
  rw [start_live,Nat.zero_add] at cap
  exact cap

theorem input_cost (s : Schedule) : (gather s.rows).1 ≤ s.rows.length * (3 * Index.ceiling s.size) := by
  rw [s.count]; exact (gather_cost s.rows).2

theorem smaller (s : Schedule) : s.size ≤ s.rows.length := by
  rw [s.count]; exact (gather_cost s.rows).1

theorem bound (s : Schedule) :
    s.comparisons ≤ (3 * s.rows.length + 2 * s.size) * Index.ceiling s.size := by
  rw [Nat.add_mul,Nat.mul_comm 3 s.rows.length,Nat.mul_comm 2 s.size,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.add_le_add s.input_cost s.output_cost

end Schedule

end Ecma262.CollectionCost.GroupingCost

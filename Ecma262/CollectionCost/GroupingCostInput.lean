module

public import Ecma262.CollectionCost.GroupingDispatch
public import Ecma262.CollectionCost.OrderedAverage

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
Comparison cost of §24 Map.groupBy. The counter is kept on the concrete
persistent indexes. It cannot be an observable field of Storage, since
equal slot sequences can have different tree shapes and lookup depths.
The erasure lemmas tie the instrumented state transitions to those used
by the executable grouping loop. No rebalancing by rebuilding from a
slot sequence takes place between requests.
-/
namespace Ecma262.CollectionCost.GroupingCost
open Collections Grouping
open CollectionKeys.Grouping (asEntries)

def start (α : Type) : Ordered α := Ordered.ofEntries []

theorem start_view (α : Type) : (start α).view = [] := Ordered.view_ofEntries _

theorem start_live (α : Type) : (start α).live = 0 := by
  rw [(start α).count,start_view]; rfl

theorem ceiling_mono {n m : Nat} (h : n ≤ m) : Index.ceiling n ≤ Index.ceiling m := by
  have log : (n+1).log2 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.add_le_add_right h 1))
  unfold Index.ceiling
  omega

abbrev Tree := Ordered (List Value)

/-- One keyed read, then the two descents (key and position) of put. -/
def inputStep (s : Tree) (k v : Value) : Nat × Tree :=
  let read := s.index.access k
  let change := s.update k (v :: (read.2.map Prod.snd).getD [])
  (read.1 + change.1,change.2)

theorem erase_step (s : Tree) (k v : Value) :
    Storage.store (inputStep s k v).2 = accept (Storage.store s) k v := rfl

theorem step_cost (s : Tree) (k v : Value) :
    (inputStep s k v).1 ≤ 3 * Index.ceiling s.live := accept_bound s k v

theorem step_growth (s : Tree) (k v : Value) :
    s.live ≤ (inputStep s k v).2.live ∧ (inputStep s k v).2.live ≤ s.live + 1 := by
  let vs := v :: (s.read k).getD []
  change s.live ≤ (s.put k vs).live ∧ (s.put k vs).live ≤ s.live+1
  rw [(s.put k vs).count,s.put_eq,CollectionKeys.size_put,s.count]
  split <;> omega

def loop (s : Tree) : Rows → Nat × Tree
  | [] => (0,s)
  | (k,v)::tail =>
    let one := inputStep s k v
    let rest := loop one.2 tail
    (one.1 + rest.1,rest.2)

theorem erase_loop (s : Tree) (rows : Rows) :
    Storage.store (loop s rows).2 =
      rows.foldl (fun b kv => accept b kv.1 kv.2) (Storage.store s) := by
  induction rows generalizing s with
  | nil => rfl
  | cons kv tail ih => obtain ⟨k,v⟩ := kv; rw [loop,List.foldl_cons,ih,erase_step]

theorem ordered_loop (s : Tree) (rows : Rows) :
    ordered (loop s rows).2 = batch (Storage.store s) rows := by
  change finish (Storage.store (loop s rows).2) = _
  rw [erase_loop]; rfl

def gather (rows : Rows) := loop (start (List Value)) rows

theorem gathered (rows : Rows) :
    ordered (gather rows).2 = batch Grouping.empty rows := by
  rw [gather,ordered_loop]
  exact congrArg (fun s => batch s rows) (Storage.ext (start_view _))

theorem loop_cost (s : Tree) (rows : Rows) :
    let work := loop s rows
    s.live ≤ work.2.live ∧ work.2.live ≤ s.live + rows.length ∧
    work.1 ≤ rows.length * (3 * Index.ceiling work.2.live) := by
  induction rows generalizing s with
  | nil => simp [loop]
  | cons kv tail ih =>
    obtain ⟨k,v⟩ := kv
    have growth := step_growth s k v
    obtain ⟨lower,upper,cost⟩ := ih (inputStep s k v).2
    have step := Nat.le_trans (step_cost s k v)
      (Nat.mul_le_mul_left 3 (ceiling_mono (Nat.le_trans growth.1 lower)))
    simp only [loop,List.length_cons,Nat.succ_mul tail.length]
    exact ⟨Nat.le_trans growth.1 lower,by omega,by omega⟩

private theorem unpack_length (xs : Entries (List Value)) : (unpack xs).length = size xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨k,vs⟩ <;> simp [unpack,size] at ih ⊢ <;> omega

theorem ordered_length (s : Tree) : (ordered s).length = s.live := by
  rw [ordered_eq,unpack_length,s.count]

theorem valid (rows : Rows) :
    CollectionKeys.Valid (asEntries (batch Grouping.empty rows)) := by
  suffices ∀ s, CollectionKeys.Valid (asEntries (finish s)) →
      CollectionKeys.Valid (asEntries (batch s rows)) by
    apply this
    rw [finish_empty]; exact .nil
  induction rows with
  | nil => exact fun _ h => h
  | cons kv tail ih =>
    obtain ⟨k,v⟩ := kv
    intro s ok
    rw [batch_cons]
    apply ih
    rw [finish_accept]; exact CollectionKeys.Grouping.canonical_update ok k v

theorem keys_asEntries (gs : Output) : CollectionKeys.keys (asEntries gs) = gs.map Prod.fst := by
  induction gs with
  | nil => rfl
  | cons x _ ih => exact congrArg (x.1 :: ·) ih

theorem keys (rows : Rows) : (batch Grouping.empty rows).map Prod.fst = order rows := by
  rw [← keys_asEntries,ordered_keys,finish_empty,show CollectionKeys.keys (asEntries []) = [] from rfl,
    CollectionOrder.extend_empty]
  rfl

theorem order_ok (rows : Rows) :
    (order rows).Nodup ∧ ∀ k ∈ order rows, canon k = k := by
  rw [← keys,← keys_asEntries]
  exact ⟨(valid rows).unique,(valid rows).canonical⟩

theorem live (rows : Rows) : (gather rows).2.live = (order rows).length := by
  rw [← ordered_length,gathered,← keys,List.length_map]

theorem gather_cost (rows : Rows) :
    (order rows).length ≤ rows.length ∧
      (gather rows).1 ≤ rows.length * (3 * Index.ceiling (order rows).length) := by
  have work := (loop_cost (start _) rows).2
  change (gather rows).2.live ≤ (start (List Value)).live + rows.length ∧
    (gather rows).1 ≤ rows.length * (3 * Index.ceiling (gather rows).2.live) at work
  rwa [start_live,Nat.zero_add,live] at work

def mass (gs : Output) := (gs.map (fun row => row.2.length)).sum

private theorem add_mass (gs : Output) (k v : Value) :
    mass (Runtime.addToGroup k v gs) = mass gs + 1 := by
  induction gs with
  | nil => simp [mass,Runtime.addToGroup]
  | cons kv gs ih =>
    obtain ⟨j,vs⟩ := kv
    by_cases eq : k = j <;> simp [mass,Runtime.addToGroup,eq] at ih ⊢ <;> omega

/-- Materialization visits one group per live position and reverses group
payloads totalling exactly one list cell per callback result. -/
theorem mass_gathered (rows : Rows) : mass (ordered (gather rows).2) = rows.length := by
  have aux : ∀ s, mass (batch s rows) = mass (finish s) + rows.length := by
    induction rows with
    | nil => exact fun _ => rfl
    | cons kv tail ih =>
      obtain ⟨k,v⟩ := kv
      intro s
      rw [batch_cons,ih,finish_accept,add_mass,List.length_cons]
      omega
  rw [gathered,aux,finish_empty,show mass [] = 0 from rfl,Nat.zero_add]

end Ecma262.CollectionCost.GroupingCost

module

public import Ecma262.CollectionCost.IndexInsert
public import Ecma262.ValueDomain.Arithmetic

@[expose] public section

namespace Ecma262.CollectionCost.Index
open ValueDomain Collections

variable {α : Type}

inductive Operation (α : Type) where
  | read
  | write (v : α)
  | remove
  | insertIfAbsent (v : α)

/-- A query on a pre-existing index. All samples at size n have n live
entries, but may have different layouts, histories, hits and misses. -/
structure Query (α : Type) (n : Nat) where
  index : Index α
  key : Value
  op : Operation α
  represents : ∃ xs, index.Agrees xs ∧ size xs = n

def sample (xs : Entries α) (q : Value) (op : Operation α := .read) : Query α (size xs) :=
  ⟨build xs,q,op,xs,built xs,rfl⟩

def ticks {n : Nat} (q : Query α n) : Nat :=
  match q.op with
  | .read => (q.index.access q.key).1
  | .write v => (q.index.put q.key v).1
  | .remove => (q.index.delete q.key).1
  | .insertIfAbsent v => (q.index.getOrInsert q.key v).1

theorem ticks_eq {n : Nat} (q : Query α n) : ticks q = (q.index.access q.key).1 := by
  unfold ticks
  cases q.op <;> simp [put_count,delete_count,insert_count]

theorem ticks_bound {n : Nat} (q : Query α n) : ticks q ≤ ceiling n := by
  obtain ⟨xs,ok,h⟩ := q.represents
  rw [ticks_eq]
  conv => rhs; rw [← h]
  exact ok.bound q.key

theorem total_bound {n : Nat} (qs : List (Query α n)) :
    (qs.map ticks).sum ≤ qs.length * ceiling n := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (ticks_bound q)

/-- Exact arithmetic mean of a finite multiset of point accesses.
Repeated queries implement weights. Set the empty sample's time to zero. -/
noncomputable def mean {n : Nat} (qs : List (Query α n)) : Real :=
  Real.divide (Real.ofInt (qs.map ticks).sum) (Real.ofInt (max 1 qs.length : Nat))
    (Real.ofInt_nonzero (by omega))

theorem mean_exact {n : Nat} (qs : List (Query α n)) :
    mean qs * Real.ofInt qs.length = Real.ofInt (qs.map ticks).sum := by
  cases qs with
  | nil => exact Real.mul_zero _
  | cons q qs =>
    unfold mean
    simp only [List.length_cons,Nat.max_eq_right (Nat.succ_pos _)]
    exact Real.divide_mul ..

theorem mean_floor {n : Nat} (qs : List (Query α n)) :
    (mean qs).floor = ↑((qs.map ticks).sum / qs.length : Nat) := by
  by_cases h : qs.length = 0
  · have e : max 1 qs.length = 1 := by omega
    have ft : (mean qs).floor = ((qs.map ticks).sum : Int) / (max 1 qs.length : Nat) :=
      Real.rational_floor (by omega) (Real.divide_mul ..)
    rw [ft,e,List.length_eq_zero_iff.mp h]
    simp
  rw [Int.natCast_ediv]
  exact Real.rational_floor (by omega) (mean_exact qs)

abbrev Workload (α : Type) := (n : Nat) → List (Query α n)

noncomputable def average (w : Workload α) : Average where
  time n := mean (w n)
  nonnegative n := by rw [← Real.floor_spec,mean_floor]; exact Int.natCast_nonneg _

theorem sublinear (w : Workload α) : Sublinear (average w) := by
  rw [floor_iff]
  intro k hk
  obtain ⟨b,h⟩ := ceiling_small k hk
  refine ⟨b,fun n hn => ?_⟩
  change (mean (w n)).floor.toNat * k < n
  rw [mean_floor,Int.toNat_natCast]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right k (Nat.div_le_of_le_mul (total_bound (w n)))) (h n hn)

def Payload : Kind → Type
  | .map | .weakMap => Value
  | .set | .weakSet => Unit

/-- The four §24 access bounds for this comparison-count model. Neither
the construction cost nor weak-key admission or reclamation is a lookup. -/
theorem obligations (w : (k : Kind) → Workload (Payload k)) :
    Obligations (fun k => average (w k)) := fun k => sublinear (w k)

end Ecma262.CollectionCost.Index

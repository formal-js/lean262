module

public import Ecma262.CollectionCost.IndexAverage
public import Ecma262.CollectionCost.OrderedReserve

@[expose] public section

/-!
## §24 access cost for the jointly maintained indexes

Each call starts with a previously built, consistent persistent state. Its
size is the number of live entries *before* the call. Count one unit per
comparison between the requested ECMAScript key and a stored key, or
between a requested slot number and a stored slot number. The measured
programs use the counters of the actual tree descents. Updates can visit
both trees. Cursor advance only searches the slot tree. A completed cursor,
clear and reading a cached size require no such comparisons.

This comparison model excludes the operand-dependent cost of comparing
strings, BigInts and slot numbers, and excludes allocation, rotations, GC,
construction, host and callback work. A computed miss uses separate accesses
before and after the callback, each measured in the state at that point.
One iterator step is one operation, not a whole iteration. Samples can
mix operations and layouts, and may repeat observations with any frequency.
The mean is taken in the mathematical reals, with zero for an empty sample.
-/

namespace Ecma262.CollectionCost.Ordered
open Collections ValueDomain

inductive Operation : Type → Type 1 where
  | read (k : Value) : Operation α
  | put (k : Value) (v : α) : Operation α
  | remove (k : Value) : Operation α
  | reserve (k v : Value) : Operation Value
  | advance (cursor : Cursor) : Operation α
  | clear : Operation α
  | size : Operation α

variable {α : Type}

def comparisons (s : Ordered α) : Operation α → Nat
  | .read k => (s.index.access k).1
  | .put k v => (s.update k v).1
  | .remove k => (s.erase k).1
  | .reserve k v => (s.insert k v).1
  | .advance c => (s.step c).1
  | .clear | .size => 0

theorem comparisons_bound (s : Ordered α) (op : Operation α) :
    s.comparisons op ≤ 2 * Index.ceiling s.live := by
  cases op with
  | read k => exact Nat.le_trans (s.access_bound k) (by omega)
  | put k v => exact s.update_bound k v
  | remove k => exact s.erase_bound k
  | reserve k v => exact s.insert_bound k v
  | advance c => exact Nat.le_trans (s.step_bound c) (by omega)
  | clear | size => exact Nat.zero_le _

structure Query (α : Type) (n : Nat) where
  state : Ordered α
  op : Operation α
  atSize : state.live = n

variable {n : Nat}

def ticks (q : Query α n) := q.state.comparisons q.op

theorem total_bound (qs : List (Query α n)) :
    (qs.map ticks).sum ≤ qs.length * (2 * Index.ceiling n) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have tick := q.state.comparisons_bound q.op
    rw [q.atSize] at tick
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih tick

noncomputable def mean (qs : List (Query α n)) : Real :=
  Real.divide (Real.ofInt (qs.map ticks).sum) (Real.ofInt (max 1 qs.length : Nat))
    (Real.ofInt_nonzero (by omega))

theorem mean_exact (qs : List (Query α n)) :
    mean qs * Real.ofInt qs.length = Real.ofInt (qs.map ticks).sum := by
  cases qs with
  | nil => exact Real.mul_zero _
  | cons q qs =>
    unfold mean
    simp only [List.length_cons,Nat.max_eq_right (Nat.succ_pos _)]
    exact Real.divide_mul ..

theorem mean_floor (qs : List (Query α n)) :
    (mean qs).floor = ↑((qs.map ticks).sum / (max 1 qs.length) : Nat) := by
  rw [Int.natCast_ediv]
  exact Real.rational_floor (by omega) (Real.divide_mul ..)

theorem average_bound (qs : List (Query α n)) :
    mean qs ≤ Real.ofInt ((2 * Index.ceiling n : Nat) : Int) := by
  have upper : (qs.map ticks).sum ≤ max 1 qs.length * (2 * Index.ceiling n) :=
    Nat.le_trans (total_bound qs) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  have pos : 0 < Real.ofInt (max 1 qs.length : Nat) :=
    (Real.ofInt_lt 0 _).mpr (by omega)
  rw [← Real.mul_le_iff pos,Real.ofInt_product]
  unfold mean
  rw [Real.divide_mul,Real.ofInt_le,Int.mul_comm,← Int.natCast_mul]
  omega

abbrev Workload (α : Type) := (n : Nat) → List (Query α n)

noncomputable def average (w : Workload α) : Average where
  time i := mean (w i)
  nonnegative i := by rw [← Real.floor_spec,mean_floor]; exact Int.natCast_nonneg _

theorem sublinear (w : Workload α) : Sublinear (average w) := by
  rw [floor_iff]
  intro k hk
  obtain ⟨b,h⟩ := double_small k hk
  refine ⟨b,fun i hi => ?_⟩
  change (mean (w i)).floor.toNat * k < i
  rw [mean_floor,Int.toNat_natCast]
  have cap := Nat.le_trans (total_bound (w i))
    (Nat.mul_le_mul_right _ (Nat.le_max_right 1 (w i).length))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.div_le_of_le_mul cap)) (h i hi)

/-- Map and Set keep the order index. WeakMap and WeakSet use just the
key index, with no externally visible enumeration order. -/
theorem obligations (m : Workload Value) (s : Workload Unit)
    (wm : Index.Workload Value) (ws : Index.Workload Unit) :
    Obligations (fun k => match k with
      | .map => average m
      | .set => average s
      | .weakMap => Index.average wm
      | .weakSet => Index.average ws) := by
  intro k
  cases k with
  | map => exact sublinear m
  | set => exact sublinear s
  | weakMap => exact Index.sublinear wm
  | weakSet => exact Index.sublinear ws

end Ecma262.CollectionCost.Ordered

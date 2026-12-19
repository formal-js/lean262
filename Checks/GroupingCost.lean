import Ecma262.CollectionCost.GroupingCostWrites

namespace Checks.GroupingCost
open Ecma262 Ecma262.Runtime Ecma262.CollectionCost Ecma262.CollectionCost.Grouping
open Ecma262.CollectionCost.GroupingCost

private def neg := Value.number .negZero
private def pos := Value.number .zero
private def nan := Value.number .nan
private def sym := Value.symbol ⟨7⟩
private def obj := Value.object ⟨7⟩
private def arrayAt (n : Nat) := Value.object ⟨100+n⟩

private def mixed : Schedule :=
  ⟨[(neg,.bigint 1),(nan,.null),(pos,.bigint 3),(sym,.undefined),(obj,pos),
    (nan,.undefined),(neg,nan),(sym,obj)],
   [(pos,arrayAt 0),(nan,arrayAt 1),(sym,arrayAt 2),(obj,arrayAt 3)],by decide +kernel⟩

private def constantKey : Schedule :=
  ⟨List.replicate 10 (neg,.undefined),[(pos,arrayAt 0)],by decide +kernel⟩

private def ascending : Schedule :=
  ⟨(List.range 8).map fun (n : Nat) => (.bigint n,.null),
   (List.range 8).map fun (n : Nat) => (.bigint n,arrayAt n),by decide +kernel⟩

private def emptyCall : Schedule := ⟨[],[],rfl⟩

/-- Count actual descents on empty trees, repeatedly overwritten buckets,
interleaved aliases and monotone fresh input (including rotations). -/
theorem exact_counts :
    [emptyCall,constantKey,mixed,ascending].map
      (fun s => ((gather s.rows).1,(publishAll s.pairs).1,s.comparisons,s.size)) =
      [(0,0,0,0),(27,0,27,1),(33,10,43,4),(51,34,85,8)] := by
  decide +kernel

theorem output_order :
    (publishAll mixed.pairs).2.view =
      [some (pos,arrayAt 0),some (nan,arrayAt 1),some (sym,arrayAt 2),some (obj,arrayAt 3)] ∧
    ordered (gather mixed.rows).2 =
      [(pos,[.bigint 1,.bigint 3,nan]),(nan,[.null,.undefined]),
       (sym,[.undefined,obj]),(obj,[pos])] := by
  decide +kernel

/-- The cost model applies to every mathematical size; this family has
one distinct group and one insertion for each item. -/
def distinct (n : Nat) : Schedule where
  rows := (List.range n).map fun (i : Nat) => (.bigint i,.null)
  pairs := (List.range n).map fun (i : Nat) => (.bigint i,arrayAt i)
  aligned := by
    simp only [order,List.map_map,Function.comp_def]
    change ((List.range n).map fun (i : Nat) => Value.bigint i) =
      ((List.range n).map fun (i : Nat) => Value.bigint i).eraseDups
    apply Eq.symm
    apply Ecma262.CollectionOrder.distinct
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (Int.ofNat_inj.mp (Value.bigint.inj eq))) List.nodup_range

theorem all_sizes (n : Nat) :
    (distinct n).rows.length = n ∧ (distinct n).size = n ∧
    (distinct n).comparisons ≤ 5*n*Index.ceiling n := by
  have lengths : (distinct n).rows.length = n ∧ (distinct n).size = n := by
    simp [distinct,Schedule.size]
  have cap := (distinct n).bound
  rw [lengths.1,lengths.2,show 3*n+2*n = 5*n by omega] at cap
  exact ⟨lengths.1,lengths.2,cap⟩

def workloads : Workload := fun n => [⟨distinct n,Nat.le_of_eq (all_sizes n).2.1⟩]

theorem sublinear_all_sizes : Sublinear (average workloads) := sublinear workloads

end Checks.GroupingCost

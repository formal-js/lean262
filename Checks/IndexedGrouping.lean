import Ecma262.CollectionCost.GroupingResult

namespace Checks.IndexedGrouping
open Ecma262 Ecma262.Runtime Ecma262.CollectionCost Ecma262.CollectionCost.Grouping
open Ecma262.Collections

private def neg := Value.number .negZero
private def pos := Value.number .zero
private def nan := Value.number .nan
private def sym := Value.symbol ⟨7⟩
private def obj := Value.object ⟨7⟩

private def rows : Rows :=
  [(neg,.bigint 1),(nan,.null),(pos,.bigint 3),(sym,.undefined),(obj,pos),
   (nan,.undefined),(neg,nan),(sym,obj)]

/-- Callback keys use SameValueZero. Only the key is canonicalized. -/
theorem interleaved :
    batch Grouping.empty rows =
      [(pos,[.bigint 1,.bigint 3,nan]),(nan,[.null,.undefined]),
       (sym,[.undefined,obj]),(obj,[pos])] := by
  decide +kernel

theorem agreed :
    batch Grouping.empty rows = expected rows := by
  decide +kernel

/-- Final insertion is a raw append, even if the constructor were to
supply holes, uncanonicalized entries and an already occupied key. -/
theorem append_existing :
    let t := Ordered.ofEntries ([some (pos,obj),none,some (pos,sym),some (neg,nan)] : MapData)
    let z := Grouping.append t pos .undefined
    z.2.next (.active 0) = (some (pos,obj),.active 1) ∧
    z.2.next (.active 2) = (some (pos,sym),.active 3) ∧
    z.2.next (.active 4) = (some (pos,.undefined),.active 5) ∧
    z.2.index.next = 5 := by
  decide +kernel

variable {δ : Dispatch} {h m z f : Heap} {r : Realm} {it : IteratorRecord}
  {cb v err : Value} {g : Buckets} {out : Outcome (Grouping.State ⊕ Output)}

theorem null_items : Runs δ h (indexed r .null cb) h (.error (.fault .typeError)) := by
  exact .done

theorem overflow :
    Runs δ h (Grouping.step r it cb (2^53-1,g)) f out ↔
      IteratorAbrupt.Fresh δ r it .typeError h f out := by
  simp only [Grouping.step,Nat.le_refl,ite_true]
  exact SumProof.close_error_iff r it .typeError out

theorem throws (take : Runs δ h (it.takeValue r) m (.ok (some v)))
    (called : Runs δ m (call cb .undefined [v,.number (.ofInt 0)]) z (.error (.thrown err)))
    (clean : Runs δ z (SumProof.cleanup r it) f reply) :
    Runs δ h (Grouping.step r it cb (0,g)) f (.error (.thrown err)) := by
  simp only [Grouping.step,show ¬(0:Nat)≥2^53-1 by decide,ite_false]
  apply take.bind_normal
  apply Runs.bind_abrupt
  exact IteratorAbrupt.on_abrupt.mpr ⟨z,.error (.thrown err),called,rfl,_,clean⟩

theorem same_errors (items : Value) (e : Abrupt) :
    Runs δ h (indexed r items cb) f (.error e) ↔
      Runs δ h (mapGroupBy r items cb) f (.error e) := indexed_iff r items cb

end Checks.IndexedGrouping

module

public import Ecma262.Runtime.IteratorVisitAudit.First
public import Ecma262.Runtime.IteratorVisitAudit.Finite

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Finite
open ReferenceRecords
open ArrayFrom.Closing (record)
open IteratorTransformAudit (publicCall)
open IteratorConstructors (Installed)
open WeakConstructors (enter)
open IteratorFn (Visit)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Realm} {h : Heap} {o pop id value done fn : ObjectId}

def result : Visit → Value
  | .some | .every => .boolean true
  | .find => .number .nan
  | .forEach => .undefined

def finalHeap (h : Heap) (o pop id value done : ObjectId) : Visit → Heap
  | .some | .find => afterOne h o pop id value done
  | .forEach | .every => afterTwo h o pop id value done

/-- Number.isNaN observes exactly the NaN first value. Some and find
consume one slot, whereas every and forEach additionally consume the
completion sentinel. -/
theorem Input.visit (p : Input r h o pop id value done fn) (mode : Visit) :
    IteratorVisitAudit.visit (ecmaDispatch r) r mode (.object o) (.object fn) h
      (finalHeap h o pop id value done mode) (.ok (result mode)) := by
  let a := afterOne h o pop id value done
  have test := p.test (.number .nan) [.number (counter 0)]
  apply visit_ok.mpr
  cases mode with
  | every | forEach =>
    exact ⟨h,_,a,[(.number .nan,.boolean true)],p.started,
      .cons ⟨_,p.yield,test,rfl⟩ .nil,.inl ⟨p.exhaust,rfl⟩⟩
  | some | find =>
    exact ⟨h,_,h,[],p.started,.nil,
      .inr ⟨_,_,_,_,p.yield,test,rfl,.inr ⟨_,p.closed⟩⟩⟩

theorem Input.public_visit (p : Input r h o pop id value done fn)
    (live : Installed r h) (mode : Visit) :
    ∃ f c, Runs (ecmaDispatch r) h
      (publicCall r (Op.visit mode).member (.object o) [.object fn]) f (.ok (result mode)) ∧
      f.objects o = some c ∧ c.base.own (key "1") = none ∧
      c.base.own (key "0") = (match mode with
        | .some | .find => some (DestructuringAudit.Fresh.data (.object done))
        | .every | .forEach => none) := by
  obtain ⟨method,link⟩ := live.methods _ (listed (.visit mode) r)
  let a := enter h r method
  let last := finalHeap a o pop id value done mode
  have ran : Runs (ecmaDispatch r) h
      (publicCall r (Op.visit mode).member (.object o) [.object fn])
      {last with contexts := h.contexts} (.ok (result mode)) :=
    (public_iff live link).mpr ⟨last,(p.entered method).visit mode,rfl⟩
  cases mode <;> exact ⟨_,_,ran,Heap.get_set ..,rfl,rfl⟩

/-- Reduce with an omitted initial value returns the seed NaN without
calling Number.isNaN. A supplied value produces a Boolean, determined
by the accumulator rather than by the NaN second argument. -/
theorem Input.reduce (p : Input r h o pop id value done fn) (seedValue : Option Value) :
    IteratorVisitAudit.reduce (ecmaDispatch r) r (.object o) (.object fn) seedValue h
      (afterTwo h o pop id value done) (.ok (match seedValue with
        | none => .number .nan
        | some x => .boolean (numberIsNaN x))) := by
  let a := afterOne h o pop id value done
  refine .inl ⟨h,_,p.started,?_⟩
  cases seedValue with
  | none =>
    exact .inl ⟨a,(.number .nan,1),seed_ok.mpr (.inr ⟨rfl,rfl,p.yield⟩),
      fold_ok.mpr ⟨a,[],.nil,p.exhaust,rfl⟩⟩
  | some x =>
    exact .inl ⟨h,(x,0),seed_ok.mpr (.inl ⟨rfl,rfl,rfl⟩),
      fold_ok.mpr ⟨a,[(.number .nan,.boolean (numberIsNaN x))],
        .cons ⟨_,p.yield,p.test x [.number .nan,.number (counter 0)],rfl⟩ .nil,p.exhaust,rfl⟩⟩

theorem Input.public_reduce (p : Input r h o pop id value done fn) (live : Installed r h)
    (seedValue : Option Value) :
    ∃ f c, Runs (ecmaDispatch r) h (publicCall r Op.reduce.member (.object o)
      (.object fn :: seedValue.toList)) f (.ok (match seedValue with
        | none => .number .nan
        | some x => .boolean (numberIsNaN x))) ∧
      f.objects o = some c ∧ c.base.own (key "1") = none ∧ c.base.own (key "0") = none ∧
      c.base.own lengthKey = some (ArrayInstances.lengthProp 0 true) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .reduce r)
  let a := enter h r method
  let last := afterTwo a o pop id value done
  refine ⟨{last with contexts := h.contexts},_,(public_iff live link).mpr
    ⟨last,?_,rfl⟩,Heap.get_set ..,rfl,rfl,rfl⟩
  cases seedValue <;> exact (p.entered method).reduce _

end Ecma262.Runtime.IteratorVisitAudit.Finite

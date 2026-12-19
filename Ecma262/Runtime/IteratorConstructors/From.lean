module

public import Ecma262.Runtime.IteratorConstructors.Creation
public import Ecma262.Runtime.IteratorConstructors.Async

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open WeakConstructors (enter)
open AsyncFromSyncAudit (bare)
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options} {o fn id : ObjectId}
  {recv v : Value} {c : Cell} {m : Method}
local notation "dispatch" => ecmaDispatch initial opts

theorem Installed.entered (live : Installed r h) (fn : ObjectId) :
    Installed r (enter h r fn) := by
  refine ⟨live.ctor.after rfl,live.global,live.forward,live.helperTag,live.noAsyncGlobal,
    live.noAsyncCtor,fun p mem => ⟨(live.parents p mem).live⟩,?_,?_⟩
  · intro m mem
    obtain ⟨obj,link⟩ := live.methods m mem
    exact ⟨obj,link.descriptor,link.entry.after rfl⟩
  · intro a
    obtain ⟨g,s,pair⟩ := live.access a
    exact ⟨g,s,pair.descriptor,pair.getter.after rfl,pair.setter.after rfl⟩

/-- OrdinaryHasInstance on the actual Iterator function, reducing only
the traversal of the instance chain to a separate operation. -/
theorem Installed.instance_of (live : Installed r h)
    (check : Runs dispatch h (prototypeContains o r.iteratorProto) h (.ok yes)) :
    Runs dispatch h (ordinaryHasInstance r (.object r.iteratorConstructor) (.object o)) h
      (.ok yes) := by
  obtain ⟨c,found,_,flavor,callable,_⟩ := live.ctor.live
  refine .loop (.stop (.step (.read found) ?_)) .done
  simp only [Program.bind,callable,Bool.false_eq_true,ite_false]
  refine .step (.read found) ?_
  simp only [Program.bind,flavor]
  have get : Runs dispatch h (get r.iteratorConstructor (key "prototype")) h
      (.ok (.object r.iteratorProto)) := live.static live.forward _
  exact Runs.bind_normal get
    (Runs.bind_normal (p := requireObject (.object r.iteratorProto)) (a := r.iteratorProto)
      .done (Runs.bind_normal check .done))

theorem Installed.identity (live : Installed r h) :
    ∃ fn, Linked r h ⟨.iterator,.sym r.iteratorSymbol,lit "[Symbol.iterator]",0,.identity⟩ fn :=
  live.methods _ (by simp [catalog])

/-- A generic ordinary iterator with an own next property inherits the
identity method. The next property is retrieved but is not called by from. -/
theorem Installed.already (live : Installed r h) (found : h.objects o = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (parent : c.base.prototype = some r.iteratorProto) (symbol : c.base.own (.sym r.iteratorSymbol) = none)
    (next : c.base.own (key "next") = some ⟨.data v writable,enumerable,configurable⟩) :
    Runs dispatch h (IteratorFn.fromSource r (.object o)) h (.ok (.object o)) := by
  obtain ⟨id,link⟩ := live.identity
  obtain ⟨f,method,_,_,callable,_⟩ := link.entry.live
  have lookup : Runs dispatch h (get o (.sym r.iteratorSymbol)) h (.ok (.object id)) :=
    inherited found kind plain parent symbol (link.lookup live _)
  have getId : Runs dispatch h (getMethod r (.object o) (.sym r.iteratorSymbol)) h (.ok (some id)) := by
    unfold getMethod
    apply Runs.bind_normal (p := getV r (.object o) _) lookup
    refine .step (.read method) ?_
    simp only [Program.bind,callable,ite_true]
    exact .done
  have getNext : Runs dispatch h (get o (key "next")) h (.ok v) := by
    refine .step (.invoke found (body := ordinaryGet o (key "next") (.object o)) ?_ ?_) .done
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
    refine .step (.invoke found
      (body := .done (some ⟨.data v writable,enumerable,configurable⟩)) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,next]
  have direct : Runs dispatch h (getIteratorDirect o) h (.ok ⟨o,v,false⟩) :=
    Runs.bind_normal getNext .done
  have methodRun : Runs dispatch h (getIteratorFromMethod (.object o) id) h (.ok ⟨o,v,false⟩) := by
    unfold getIteratorFromMethod
    apply Runs.bind_normal (link.identity (Or.inl rfl) _ _)
    exact direct
  have pre : Runs dispatch h (getIteratorFlattenable r (.object o) true) h (.ok ⟨o,v,false⟩) := by
    unfold getIteratorFlattenable
    rw [ite_eq_right (show ¬ ((Value.object o).kind ≠ .object ∧
      (true = false ∨ (Value.object o).kind ≠ .string)) from fun e => e.1 rfl)]
    exact Runs.bind_normal getId methodRun
  have chain : Runs dispatch h (prototypeContains o r.iteratorProto) h (.ok true) := by
    refine .loop (.stop (.step (.invoke found (body := .done (some r.iteratorProto)) ?_ .done)
      ?_)) .done
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,parent]
    · simp only [Program.bind,↓reduceIte]
      exact .done
  exact from_iff.mpr ⟨h,_,h,true,pre,live.instance_of chain,⟨rfl,rfl⟩⟩

theorem Linked.unchanged (link : Linked r h m fn) (tag : m.code = .eager .fromSource)
    (live : Installed r h) (found : h.objects o = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (parent : c.base.prototype = some r.iteratorProto) (symbol : c.base.own (.sym r.iteratorSymbol) = none)
    (next : c.base.own (key "next") = some ⟨.data v writable,enumerable,configurable⟩) (recv : Value) :
    Runs dispatch h (call (.object fn) recv [.object o]) h (.ok (.object o)) :=
  (link.from_iff tag).mpr ⟨enter h r fn,(live.entered fn).already found kind plain parent symbol next,rfl⟩

/-- A null-prototype object with neither an iterator method nor a next
method is accepted. Calling its wrapper's next later throws. -/
theorem Linked.wrap_bare (link : Linked r h m fn) (tag : m.code = .eager .fromSource)
    (live : Installed r h) (found : h.objects o = some bare)
    (fresh : h.objects id = none) (recv : Value) :
    Runs dispatch h (call (.object fn) recv [.object o])
      (h.set id (wrapper r ⟨o,.undefined,false⟩)) (.ok (.object id)) := by
  let base := enter h r fn
  have seen : base.objects o = some bare := found
  have getNext : Runs dispatch base (get o (key "next")) base (.ok .undefined) := by
    refine .step (.invoke seen (body := ordinaryGet o (key "next") (.object o)) rfl ?_) .done
    refine .step (.invoke seen (body := .done none) rfl .done) ?_
    exact .step (.invoke seen (body := .done none) rfl .done) .done
  have pre : Runs dispatch base (getIteratorFlattenable r (.object o) true) base
      (.ok ⟨o,.undefined,false⟩) := by
    unfold getIteratorFlattenable
    rw [ite_eq_right (show ¬ ((Value.object o).kind ≠ .object ∧
      (true = false ∨ (Value.object o).kind ≠ .string)) from fun e => e.1 rfl)]
    apply Runs.bind_normal (AsyncFromSyncAudit.absent (caller := initial) (opts := opts) r seen _)
    exact Runs.bind_normal (k := fun y => .done (IteratorRecord.mk o y false)) getNext .done
  have chain : Runs dispatch base (prototypeContains o r.iteratorProto) base (.ok false) :=
    .loop (.stop (.step (.invoke seen (body := .done none) rfl .done) .done)) .done
  exact (link.from_iff tag).mpr ⟨base.set id (wrapper r ⟨o,.undefined,false⟩),
    IteratorConstructors.from_iff.mpr ⟨base,_,base,false,pre,(live.entered fn).instance_of chain,id,fresh,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.IteratorConstructors

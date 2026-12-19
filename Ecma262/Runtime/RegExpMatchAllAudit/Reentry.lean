module

public import Ecma262.Runtime.RegExpMatchAllAudit.Nested

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit.Reentry
open ReferenceRecords RegExpReplaceAudit PromiseAudit
open Enumeration (publish hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 325000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h : Heap} {s : JSString}
local notation "dispatch" => ecmaDispatch initial opts host policy

def yielded (r : Realm) (s : JSString) (h : Heap) :=
  publish r (ended r s h) outer (.object inner) false

theorem Scene.observe (scene : Scene r s h) :
    observeMatch dispatch r (current s) inner (ended r s h) (ended r s h) (.ok ()) := by
  let z := ended r s h
  have found : z.objects inner = some (hasDone r .undefined true) := Heap.get_set ..
  have parent : z.objects r.objectProto = some base := by
    rw [scene.intrinsic]
    exact scene.proto
  have missing : readKey dispatch inner (key "0") z z (.ok .undefined) := by
    refine ⟨_,ordinaryGet inner (key "0") (.object inner),found,rfl,?_⟩
    refine .step (.invoke found (body := .done none) rfl .done) ?_
    refine .step (.invoke found (body := .done (some r.objectProto)) rfl .done) ?_
    refine .step (.invoke parent (body := ordinaryGet r.objectProto (key "0") (.object inner))
      rfl ?_) .done
    refine .step (.invoke parent (body := .done none) rfl .done) ?_
    exact .step (.invoke parent (body := .done none) rfl .done) .done
  have value : matchText dispatch r inner z z (.ok (lit "undefined")) :=
    .inl ⟨_,_,missing,rfl,rfl⟩
  exact .inl ⟨_,_,value,rfl,rfl⟩

theorem Scene.outerStep (scene : Scene r s h) :
    step dispatch r obj (current s) h (yielded r s h) (.ok (.object outer)) ∧
      Finished (yielded r s h) obj := by
  have cell : (ended r s h).objects obj = some (consumed r s) := by
    simp only [ended,publish,Heap.get_other _ _ _ _ (show obj ≠ inner by decide),Heap.get_set]
  exact reentered (m := inner) rfl rfl scene.exec scene.observe ⟨_,_,cell,rfl,rfl⟩
    ⟨outer,scene.outerFresh,rfl,rfl⟩

private theorem throughResults (r : Realm) (h : Heap) (v : Value) (b : Bool) (o : ObjectId)
    (stack : ContextStack) :
    reframe (publish r h o v b) stack = publish r (reframe h stack) o v b := rfl

/-- Outer next returns { value: innerResult, done: false } although
the inner call has exhausted the same iterator. Subsequent next calls
must return fresh done results without consulting "exec" again. -/
theorem Scene.run (scene : Scene r s h) (args : List Value) :
    let f := yielded r s h
    Runs dispatch h (call (.object fn) (.object obj) args) f (.ok (.object outer)) ∧
      f.objects outer = some (hasDone r (.object inner) false) ∧
      f.objects inner = some (hasDone r .undefined true) ∧
      Finished f obj ∧
      ∀ xs last, Calls dispatch fn obj xs f last ↔ EmptyResults r xs f last := by
  intro f
  have code : Code r f fn (.regExpMethod .iteratorNext) := ⟨scene.method.live⟩
  have done := (scene.outerStep (initial := initial) (opts := opts) (host := host) (policy := policy)).2
  refine ⟨?_,Heap.get_set ..,?_,done,fun xs _ => done.iterate code xs⟩
  · rw [next_ok scene.method scene.iter (it := current s) rfl]
    let inside := entered r fn h
    refine ⟨yielded r s inside,((scene.enter fn).outerStep (initial := initial) (opts := opts)
      (host := host) (policy := policy)).1,?_⟩
    change f = reframe (yielded r s inside) h.contexts
    rw [yielded,throughResults,throughEnd]
    rfl
  · have firstSeen : (ended r s h).objects inner = some (hasDone r .undefined true) :=
      Heap.get_set ..
    simp only [f,yielded,publish,Heap.get_other _ _ _ _ (show inner ≠ outer by decide),firstSeen]

end Ecma262.Runtime.RegExpMatchAllAudit.Reentry

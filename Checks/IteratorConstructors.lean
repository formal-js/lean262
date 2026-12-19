import Ecma262.Runtime.IteratorConstructors

namespace Checks.IteratorConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IteratorConstructors
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o obj err : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem identities (installed : Installed r h) (recv : Value) (args : List Value) :
    ∃ sync async, Runs dispatch h (get r.iteratorProto (.sym r.iteratorSymbol))
      h (.ok (.object sync)) ∧ Runs dispatch h (get r.asyncIteratorProto (.sym r.asyncIteratorSymbol))
      h (.ok (.object async)) ∧ Runs dispatch h (call (.object sync) recv args) h (.ok recv) ∧
      Runs dispatch h (call (.object async) recv args) h (.ok recv) := by
  obtain ⟨sync,getSync,one⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy)
    (m := ⟨.iterator,.sym r.iteratorSymbol,lit "[Symbol.iterator]",0,.identity⟩) (by simp [catalog])
  obtain ⟨async,getAsync,two⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy)
    (m := ⟨.asyncIterator,.sym r.asyncIteratorSymbol,lit "[Symbol.asyncIterator]",0,
      .async .identity⟩) (by simp [catalog])
  exact ⟨sync,async,getSync,getAsync,one.identity (Or.inl rfl) _ _,two.identity (Or.inr rfl) _ _⟩

theorem actual_public (installed : Installed r h) (fresh : h.objects err = none) :
    Runs dispatch h (get r.iteratorProto (key "constructor")) h (.ok (.object r.iteratorConstructor)) ∧
    Runs dispatch h (get r.iteratorProto (.sym r.tagSymbol)) h (.ok (.string (lit "Iterator"))) ∧
    Runs dispatch h (construct r.iteratorConstructor)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  ⟨installed.accessor .constructor,installed.accessor .tag,installed.reject_direct fresh [] (Or.inl rfl)⟩

theorem shadow (installed : Installed r h) (fresh : h.objects o = none)
    (a : Access) (v : Value) (strict : Bool) :
    let instanceCell := ordinaryWithSlots (some r.iteratorProto) []
    let before := h.set o instanceCell
    let updated := IteratorConstructors.shadow instanceCell (a.prop r) v
    let after := before.set o updated
    Runs dispatch before (get o (a.prop r)) before (.ok (a.value r)) ∧
    Runs dispatch before (set o (a.prop r) v strict) after (.ok ()) ∧
    Runs dispatch after (get o (a.prop r)) after (.ok v) ∧
    updated.base.own (a.prop r) = some ⟨.data v true,true,true⟩ := by
  intro instanceCell before updated after
  have found : before.objects o = some instanceCell := Heap.get_set ..
  have updatedRealm := installed.extend fresh instanceCell
  obtain ⟨_,_,pair⟩ := updatedRealm.access a
  refine ⟨inherited found rfl rfl rfl rfl (pair.get updatedRealm _),
    updatedRealm.shadowing a found rfl rfl rfl rfl rfl v strict,?_,shadow_own ..⟩
  have present : after.objects o = some updated := Heap.get_set ..
  refine .step (.invoke present (body := ordinaryGet o (a.prop r) (.object o)) rfl ?_) .done
  refine .step (.invoke present (body := .done (some ⟨.data v true,true,true⟩)) ?_ .done) .done
  change some (Program.done (updated.base.own (a.prop r))) = _
  rw [show updated.base.own (a.prop r) = _ from shadow_own ..]

theorem concat_then_return (installed : Installed r h)
    (fresh : h.objects o = none) (room : h.objects obj = none) (ne : obj ≠ o) :
    ∃ concat stop mid final,
      Runs dispatch h (get r.iteratorConstructor (key "concat")) h (.ok (.object concat)) ∧
      Runs dispatch h (call (.object concat) .undefined []) mid (.ok (.object o)) ∧
      Runs dispatch mid (get o (key "return")) mid (.ok (.object stop)) ∧
      Runs dispatch mid (call (.object stop) (.object o) [.null]) final (.ok (.object obj)) ∧
      final.objects o = some (closed r (enter h r concat)) ∧
      final.objects obj = some (Enumeration.hasDone r .undefined true) := by
  obtain ⟨concat,first,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy)
    (m := named .constructor (lit "concat") 0 (.lazy .concat)) (by simp [catalog])
  let source := enter h r concat
  let before := h.set o (helper r source empty)
  have seen : before.objects o = some (helper r source empty) := Heap.get_set ..
  have unused : before.objects obj = none := (Heap.get_other _ _ _ _ ne).trans room
  obtain ⟨stop,second,method⟩ := (installed.extend fresh (helper r source empty)).inherits
    (initial := initial) (opts := opts) (host := host) (policy := policy)
    (m := named .helper (lit "return") 0 .helperReturn) (by simp [catalog]) seen rfl rfl rfl rfl
  refine ⟨concat,stop,before,_,first,link.concat_empty rfl fresh _,second,
    method.close_empty rfl seen unused _,?_,Heap.get_set ..⟩
  simp only [Enumeration.publish,Heap.get_other _ _ _ _ ne.symm,Heap.get_set,source]

theorem from_without_next (installed : Installed r h)
    (live : h.objects o = some AsyncFromSyncAudit.bare) (fresh : h.objects obj = none)
    (unused : h.objects err = none) (ne : err ≠ obj) :
    ∃ source next mid,
      Runs (ecmaDispatch initial opts) h (get r.iteratorConstructor (key "from")) h (.ok (.object source)) ∧
      Runs (ecmaDispatch initial opts) h (call (.object source) .undefined [.object o]) mid (.ok (.object obj)) ∧
      Runs (ecmaDispatch initial opts) mid (get obj (key "next")) mid (.ok (.object next)) ∧
      Runs (ecmaDispatch initial opts) mid (call (.object next) (.object obj) [.boolean true])
        (mid.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨source,first,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := {}) (policy := none)
    (m := named .constructor (lit "from") 1 (.eager .fromSource)) (by simp [catalog])
  let cell := wrapper r ⟨o,.undefined,false⟩
  let mid := h.set obj cell
  have seen : mid.objects obj = some cell := Heap.get_set ..
  obtain ⟨next,second,method⟩ := (installed.extend fresh cell).inherits
    (initial := initial) (opts := opts) (host := {}) (policy := none)
    (m := named .wrapper (lit "next") 0 (.eager .wrapNext)) (by simp [catalog]) seen rfl rfl rfl rfl
  refine ⟨source,next,mid,first,link.wrap_bare rfl installed live fresh _,second,?_⟩
  have room : mid.objects err = none := (Heap.get_other _ _ _ _ ne).trans unused
  apply method.reject room
  exact wrap_next (h := enter mid r next) (o := obj) (c := cell) (it := ⟨o,.undefined,false⟩)
    seen rfl .done

end Checks.IteratorConstructors

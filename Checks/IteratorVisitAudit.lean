import Ecma262.Runtime.IteratorVisitAudit
import Ecma262.Runtime.PromiseIteration.Empty

namespace Checks.IteratorVisitAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open WeakConstructors (enter)
open IteratorConstructors (Installed)
open IteratorTransformAudit (publicCall)
open ArrayFrom.Closing (record afterError)
open ReflectAudit.Order (Pop)
open PromiseIteration.Intrinsic (Empty)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o id ret pop value done fn err : ObjectId}

theorem last_increment :
    (counter (2^53-1)).add .one = .ofInt (2^53) ∧
    (counter (2^53)).add .one = counter (2^53) ∧
    counter (2^54+3) = .ofInt (2^53) := by
  rw [counter_succ,counter_succ]
  exact ⟨saturated (by decide),(saturated (by decide)).trans
    (saturated (by decide)).symm,saturated (by decide)⟩

/-- Lookup of return and the write of the length marker survive the
early TypeError before next acquisition, for all five public methods. -/
theorem invalid_callback (source : Identity.Source r h o id pop)
    (entry : Pop r h pop) (live : Installed r h) (free : h.objects err = none) (op : Op) :
    let last := Identity.marked r (afterError r h err) o id pop
    Runs (ecmaDispatch r) h (publicCall r op.member (.object o) []) last
      (.error (.thrown (.object err))) ∧
    last.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
    StandardObjects.own last o lengthKey = some (DestructuringAudit.Fresh.data (.number .zero)) := by
  intro last
  have ne : err ≠ o := by rintro rfl; rw [source.live] at free; contradiction
  refine ⟨?_,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),?_⟩
  · obtain ⟨method,link⟩ := live.methods _ (listed op r)
    apply (public_iff live link).mpr
    let a := enter h r method
    let finish := Identity.marked r (afterError r a err) o id pop
    have bad := (source.entered method).invalid_callback (WeakConstructors.Entry.after entry rfl) free
    refine ⟨finish,finish,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
    cases op <;> exact .inr ⟨_,bad,rfl⟩
  · simp only [last,Identity.marked,StandardObjects.own,Heap.get_set,Option.bind_some]
    exact ReflectAudit.Order.mark_at _

/-- The seed and reducer argument order matter even on a one-item
iterator. Distinct results arise in three executions of public reduce
on the same starting heap. -/
theorem one_item (p : Finite.Input r h o pop id value done fn) (live : Installed r h) :
    let call := fun args => publicCall r Op.reduce.member (.object o) (.object fn :: args)
    (∃ a, Runs (ecmaDispatch r) h (call []) a (.ok (.number .nan))) ∧
    (∃ b, Runs (ecmaDispatch r) h (call [.undefined]) b (.ok (.boolean false))) ∧
    (∃ c, Runs (ecmaDispatch r) h (call [.number .nan]) c (.ok (.boolean true))) := by
  intro call
  obtain ⟨_,_,first,_⟩ := p.public_reduce live none
  obtain ⟨_,_,second,_⟩ := p.public_reduce live (some .undefined)
  obtain ⟨_,_,third,_⟩ := p.public_reduce live (some (.number .nan))
  exact ⟨⟨_,first⟩,⟨_,second⟩,⟨_,third⟩⟩

/-- The same terminating next call consumes the empty iterator in
both cases. No return method is needed on this path. -/
theorem empty_reduce (p : Empty r h o id) (live : Installed r h) (free : h.objects err = none) :
    let call := fun args => publicCall r Op.reduce.member (.object o) (.object id :: args)
    Runs (ecmaDispatch r) h (call []) (afterError r h err) (.error (.thrown (.object err))) ∧
    Runs (ecmaDispatch r) h (call [.undefined]) h (.ok .undefined) := by
  intro call
  obtain ⟨method,link⟩ := live.methods _ (listed .reduce r)
  let a := enter h r method
  have inside : Empty r a o id := ⟨p.identity.after rfl,p.live⟩
  have get : Runs (ecmaDispatch r) a (Runtime.get o (key "next")) a (.ok (.object id)) :=
    StandardConstructors.Generic.readOwn (w := true) (e := true) (config := true) inside.live rfl rfl rfl
  have ready : start (ecmaDispatch r) r (.object o) (.object id) a a (.ok (record o id true)) := by
    refine start_ok.mpr ⟨_,_,rfl,?_,Conventions.method_iff.mp get,rfl⟩
    rw [Identity.checked inside.identity]; exact ⟨rfl,rfl⟩
  constructor
  · apply (public_iff live link).mpr
    refine ⟨a,afterError r a err,.fault .typeError,?_,⟨_,free,rfl,rfl⟩,rfl⟩
    change reduce _ _ _ _ none _ _ _
    exact .inl ⟨_,_,ready,.inr ⟨_,seed_error.mpr ⟨rfl,.inr ⟨inside.done,rfl⟩⟩,rfl⟩⟩
  · apply (public_iff live link).mpr
    exact ⟨a,.inl ⟨_,_,ready,.inl ⟨a,(.undefined,0),⟨rfl,rfl⟩,
      fold_ok.mpr ⟨a,[],.nil,inside.done,rfl⟩⟩⟩,rfl⟩

/-- The genuine identity-backed source yields indefinitely. This is
a negative result on finite Runs, not an assumed infinite witness. -/
theorem forever (p : Identity.Source r h o id ret) (live : Installed r h) (out : Outcome Value) :
    ¬Runs (ecmaDispatch r) h
      (publicCall r (Op.visit .forEach).member (.object o) [.object id]) f out :=
  p.no_completion live (.visit .forEach) True.intro []

/-- An always-yielding source terminates on its first element with the
ordinary String constructor as predicate. The truthy result "null"
causes find to return null itself and preserves the entire caller heap. -/
theorem string_predicate (p : Identity.Source r h o id id) (live : Installed r h)
    (ctor : WeakConstructors.Entry r h fn .stringCtor (lit "String") 1 true) :
    Runs (ecmaDispatch r) h
      (publicCall r (Op.visit .find).member (.object o) [.object fn]) h (.ok .null) := by
  obtain ⟨method,link⟩ := live.methods _ (listed (.visit .find) r)
  let a := enter h r method
  let it := record o id true
  have src := p.entered method
  have entry : WeakConstructors.Entry r a fn .stringCtor (lit "String") 1 true := ctor.after rfl
  have begin : start (ecmaDispatch r) r (.object o) (.object fn) a a (.ok it) := by
    rw [src.started entry]; exact ⟨rfl,rfl⟩
  have act : dispatchCall (ecmaDispatch r) (.object fn) .undefined
      [.null,.number (counter 0)] a a (.ok (.string (lit "null"))) := by
    rw [← run_call,run,entry.call_iff]
    have inside : Runs (ecmaDispatch r) (enter a r fn)
        (stringConstructor r none [.null,.number (counter 0)]) (enter a r fn)
        (.ok (.string (lit "null"))) := .done
    exact withContext_restores _ a (enter a r fn) _ _ _ (inside.expose_normal r)
  have lookup : ReferenceRecords.method (ecmaDispatch r) o (.get (key "return") (.object o))
      a a (.ok (.object id)) := by
    rw [src.read (v := .object id) rfl]; exact ⟨rfl,rfl⟩
  have cleanup : DestructuringAudit.returnMethod (ecmaDispatch r) it a a (.ok (some id)) := by
    obtain ⟨_,found,_,_,yes,_⟩ := src.identity.live
    refine .inl ⟨_,_,lookup,.inl ⟨_,_,⟨_,found,rfl,rfl⟩,?_⟩⟩
    simp only [yes,ite_true]; exact ⟨rfl,rfl⟩
  apply (public_first live link).mpr
  exact ⟨a,it,[(.null,.string (lit "null"))],a,begin,
    .stop .nil (ArrayFrom.Closing.yielded src.identity src.live) act rfl
      (.inr ⟨_,.inl ⟨_,_,cleanup,.inl ⟨_,_,ArrayFrom.Closing.identity_effect src.identity o,rfl,rfl⟩⟩⟩),
    rfl,rfl⟩

theorem html_dda (web : r.options.web.enabled = true)
    (dda : r.options.web.hasIsHTMLDDA o = true) (s : SymbolId) :
    let log : Log := [(.null,.bigint 0),(.null,.number .nan),(.null,.string JSString.empty),
      (.null,.object o),(.number .one,.symbol s)]
    outcome .find (log.find? (selects r .find)) = .number .one ∧
    outcome .some (log.find? (selects r .some)) = .boolean true ∧
    outcome .every (log.find? (selects r .every)) = .boolean false := by
  intro log
  have first : log.find? (selects r .find) = some (.number .one,.symbol s) := by
    change ([(.null,.object o),(.number .one,.symbol s)] : Log).find? (selects r .find) = _
    rw [List.find?_cons]
    simp only [selects,Value.toBoolean,web,dda,Bool.and_self,Bool.not_true]
    rfl
  exact ⟨by rw [first]; rfl,by change outcome .some (log.find? (selects r .find)) = _; rw [first]; rfl,rfl⟩

end Checks.IteratorVisitAudit

import Ecma262.Runtime.Interfaces

namespace Checks.Interfaces
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Interfaces

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Realm} {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {o method : ObjectId}
  {x y : Value} {it : IteratorRecord} {ctx : ExecutionContext} {stack : ContextStack}

/-- The interface accepts an inherited value. It also accepts a missing
done field, including when the iteration element is itself undefined. -/
theorem missing_done_inherited_value (r : Realm) {parent : ObjectId}
    (live : h.objects o = some {base := Ordinary.create (some parent)})
    (proto : h.objects parent = some {base := (Ordinary.create none).put (key "value") ⟨.data x false,false,false⟩}) :
    IteratorResult (objectDispatch r) h (.object o) (.element x) := by
  refine ⟨o,rfl,.inr ⟨rfl,⟨h,?_⟩,by simp⟩,.inl ⟨⟨h,?_⟩,?_⟩⟩
  · refine .step (.invoke live (body := ordinaryHas o (key "done")) rfl ?_) .done
    refine .step (.invoke live (body := .done none) rfl .done)
      (.step (.invoke live (body := .done (some parent)) rfl .done) ?_)
    refine .step (.invoke proto (body := ordinaryHas parent (key "done")) rfl ?_) .done
    exact .step (.invoke proto (body := .done none) rfl .done)
      (.step (.invoke proto (body := .done none) rfl .done) .done)
  · refine .step (.invoke live (body := ordinaryHas o (key "value")) rfl ?_) .done
    refine .step (.invoke live (body := .done none) rfl .done)
      (.step (.invoke live (body := .done (some parent)) rfl .done) ?_)
    refine .step (.invoke proto (body := ordinaryHas parent (key "value")) rfl ?_) .done
    exact .step (.invoke proto (body := .done (some ⟨.data x false,false,false⟩)) rfl .done) .done
  · intro v eq
    cases eq
    exact ⟨h,inherited_data_get (w := false) (e := false) (f := false) r _ _ _ _ _
      live proto rfl rfl rfl rfl rfl _⟩

theorem no_value_without_completion {v : Value}
    (step : IteratorResult δ h v (.element x)) :
    ∃ obj h', v = .object obj ∧ Runs δ h (iteratorValue obj) h' (.ok x) := by
  obtain ⟨obj,rfl,_,provided|⟨absent,_⟩⟩ := step
  · obtain ⟨h',read⟩ := provided.2 x rfl
    exact ⟨obj,h',rfl,read⟩
  · cases absent

/-- Completion is tested by ToBoolean by actual consumers. It is *not*
an interface check and skips even a throwing value getter if truthy. -/
theorem truthy_done (r : Realm)
    (done : Executes δ h (.invoke o (.get (key "done") (.object o))) h₁ (.ok x))
    (truthy : x.toBoolean r.options.web = true) :
    Runs δ h (consumeResult r (.object o)) h₁ (.ok none) := by
  refine .step done ?_
  simp only [Program.bind, pure, Program.done,truthy,↓reduceIte]
  exact .done

theorem falsy_done (r : Realm)
    (done : Executes δ h (.invoke o (.get (key "done") (.object o))) h₁ (.ok x))
    (falsy : x.toBoolean r.options.web = false)
    (value : Executes δ h₁ (.invoke o (.get (key "value") (.object o))) h₂ (.ok y)) :
    Runs δ h (consumeResult r (.object o)) h₂ (.ok (some y)) := by
  refine .step done ?_
  simp only [Program.bind,pure,Program.done,falsy,Bool.false_eq_true,↓reduceIte]
  exact .step value .done

theorem primitive_for_of (r : Realm) (primitive : x.kind ≠ .object)
    (next : Runs δ h (call it.nextMethod (.object it.iterator) []) h₁ (.ok x)) :
    Runs δ h (forNext r it .iterate) h₁ (.error (.fault .typeError)) := by
  apply for_of next
  cases x <;> first | exact .done | exact False.elim (primitive rfl)

theorem primitive_for_await (r : Realm) (primitive : x.kind ≠ .object) :
    Runs δ h (resumeForAwait r (.ok x)) h (.error (.fault .typeError)) := by
  cases x <;> first | exact .done | exact False.elim (primitive rfl)

theorem rejection_for_await (r : Realm) (e : Value) :
    Runs δ h (resumeForAwait r (.error (.thrown e))) h (.error (.thrown e)) := .done

/-- Close demands an object but never inspects done or value. Disposal
of an iterator discards even a primitive returned by the same method. -/
theorem close_and_dispose (r : Realm) (v : Value) {fn : Cell}
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (live : h₁.objects method = some {fn with callable := true})
    (returns : Executes δ h₁ (.invoke method (.call (.object it.iterator) [])) h₂ (.ok x)) :
    Runs δ h (it.close r (.ok v)) h₂ (IteratorRecord.closeDecision (.ok v) (.ok (some x))) ∧
    Runs δ h (iteratorEager r .dispose (.object it.iterator) []) h₂ (.ok .undefined) := by
  constructor
  · exact .step lookup (.step (.read live) (.step (.read live) (.step returns .done)))
  · exact .step lookup (.step (.read live) (.step (.read live) (.step returns .done)))

theorem no_optional_return (r : Realm) (v : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok .undefined)) :
    Runs δ h (it.close r (.ok v)) h₁ (.ok v) ∧
    Runs δ h (iteratorEager r .dispose (.object it.iterator) []) h₁ (.ok .undefined) :=
  ⟨.step lookup .done,.step lookup .done⟩

/-- The wrapper used by Iterator.from can forward a nonconforming result.
This is distinct from the type check used by a for-of consumer. -/
theorem wrapped_primitive (r : Realm) {cell : Cell}
    (wrapper : h.objects o = some {cell with wrappedIterator := some it})
    (next : Runs δ h (call it.nextMethod (.object it.iterator) []) h₁ (.ok x))
    (primitive : x.kind ≠ .object) :
    Runs δ h (iteratorEager r .wrapNext (.object o) []) h₁ (.ok x) ∧
    ∀ s, ¬IteratorResult δ h₁ x s :=
  ⟨.step (.read wrapper) next, fun _ => primitive_not_result primitive⟩

theorem reject_disposal (r : Realm) (reason : Value) :
    Runs δ h (resumeDispose r (.normal none) (.error (.thrown reason))) h
      (.ok (.throw reason)) := .done

theorem successful_disposal_discards_fulfillment (r : Realm) (pending : Completion) (v : Value) :
    Runs δ h (resumeDispose r pending (.ok v)) h (.ok pending) := .done

/-- A throwing disposer leaves the sync stack marked, and a second call
on that very heap cannot repeat the failed cleanup. -/
theorem failure_then_retry (r : Realm) (obj : ObjectId) (reason : Value) {cell fn : Cell}
    (live : h.objects o = some (cell.withStack false {resources := [resource obj method false]}))
    (callable : (h.set o (cell.withStack false
      {disposed := true,resources := [resource obj method false]})).objects method =
        some {fn with callable := true})
    (fails : Executes δ (h.set o (cell.withStack false
      {disposed := true,resources := [resource obj method false]}))
      (.invoke method (.call (.object obj) [])) (h.set o (cell.withStack false
        {disposed := true,resources := [resource obj method false]})) (.error (.thrown reason))) :
    ∃ h', Runs δ h (disposableMethod r false .dispose (.object o) []) h'
      (.error (.thrown reason)) ∧
      Runs δ h' (disposableMethod r false .dispose (.object o) []) h' (.ok .undefined) := by
  refine ⟨_,.step (.read live) (.step (.write live)
    (.step (.read callable) (.step fails .done))),?_⟩
  exact .step (.read (Heap.get_set _ _ _)) .done

/-- A repeated async disposal enters the real async function protocol and
resolves immediately, without awaiting or repeating any stored cleanup. -/
theorem async_retry (r : Realm) (cap : PromiseCapability) {cell : Cell}
    (resources : List DisposableResource)
    (start : Runs δ h (newIntrinsicCapability r) {h₁ with contexts := ctx :: stack} (.ok cap))
    (live : h₁.objects o = some (cell.withStack true {disposed := true,resources}))
    (resolve : Executes δ {h₁ with contexts := ctx :: stack}
      (.invoke cap.resolve (.call .undefined [.undefined])) h₂ (.ok x)) :
    Runs δ h (disposeAsyncCall r (asyncDisposal r) (.object o)) h₂ (.ok (.object cap.promise)) := by
  unfold disposeAsyncCall
  apply Runs.bind_normal start
  refine .step .contexts (.step .resolve ?_)
  refine .startAsync (.finish (h' := {h₁ with contexts := ctx :: ctx :: stack}) (result := .returnValue .undefined) ?_ (.step resolve .done)) .done
  exact .step (.read live) .done

/-- A genuine successful settlement is seen in the object state. The
interface predicate is independent of the promise's public properties. -/
theorem fulfill_fresh (δ : Dispatch) (r : Realm) (v : Value) {cell : Cell}
    (live : h.objects o = some {cell with promise := some {}}) :
    ∃ h', Runs δ h (fulfillPromise r o v) h' (.ok ()) ∧
      PromiseStateAt h' (.object o) (.fulfilled v) ∧
      Runs δ h' (isPromise (.object o)) h' (.ok true) := by
  let after := {cell with promise := some {state := .fulfilled v}}
  have state : PromiseStateAt (h.set o after) (.object o) (.fulfilled v) :=
    ⟨o,after,_,rfl,Heap.get_set _ _ _,rfl,rfl⟩
  exact ⟨_,.step (.read live) (.step .resolve (.step (.write live) .done)),
    state,is_promise δ ⟨_,state⟩⟩

variable {t : Trace δ r} {i : Nat} {c : Event t i}

/-- No requirement that a rejected promise supply an IteratorResult. -/
theorem rejected_is_permitted (s : Step) {p reason : Value} {j : Nat}
    (answer : c.answer = .ok p) (rejected : Settles t c.stop p j (.error reason)) :
    RequiredReply t .async c s := by
  constructor
  · intro _ v eq
    rw [answer] at eq
    cases eq
    rcases Nat.eq_or_lt_of_le rejected.1 with eq|lt
    · subst j
      exact ⟨_,rejected.2.2⟩
    · obtain ⟨_,_,pending⟩ := rejected.2.1 c.stop (Nat.le_refl _) lt
      exact ⟨_,pending⟩
  · rintro k value ⟨_,eq,fulfilled⟩
    rw [answer] at eq
    cases eq
    cases (settlement_unique rejected fulfilled).2

/-- If return yields a nonterminal result, the required contract can
hold despite a failure of the typical done/argument convention. -/
theorem return_can_yield (v : Value) (answer : c.answer = .ok x)
    (result : IteratorResult δ (t.heap c.stop) x (.element v)) :
    RequiredReply t .sync c (.element v) ∧ ¬TypicalReturn t .sync c (.element v) := by
  constructor
  · refine ⟨by simp,?_⟩
    rintro j y ⟨rfl,eq⟩
    rw [answer] at eq
    cases eq
    exact result
  · intro typical
    have impossible := (typical.2 (by simp)).2.1
    cases impossible

/-- Fresh result objects and an unchanged completed generator, across two
actual calls with unrelated arguments. -/
theorem done_twice (r : Realm) {g p : ObjectId} {cell : Cell}
    (gen : h.objects g = some {cell with generatorSlots := some {asynchronous := false,state := .completed}})
    (first : h.objects o = none) (second : h.objects p = none) (distinct : p ≠ o) :
    ∃ h' h'',
      Runs (objectDispatch r) h (generatorMethod r .next (.object g) x) h' (.ok (.object o)) ∧
      IteratorResult (objectDispatch r) h' (.object o) (.finished none) ∧
      Runs (objectDispatch r) h' (generatorMethod r .next (.object g) y) h'' (.ok (.object p)) ∧
      IteratorResult (objectDispatch r) h'' (.object p) (.finished none) := by
  obtain ⟨a,ra,same⟩ := completed_next r x gen first
  have fresh : (resultHeap h r o .undefined true).objects p = none := by
    simp only [resultHeap,Heap.get_other _ _ _ _ distinct,second]
  obtain ⟨b,rb,_⟩ := completed_next r y (same.trans gen) fresh
  exact ⟨_,_,a,ra,b,rb⟩

/-- A single recorded using declaration in a module has the same
automatic cleanup obligation as in a block, even on an abrupt exit. -/
theorem module_resource (r : Realm) {env : EnvId} {m : ModuleEnv} {fn : Cell}
    (pending : Completion)
    (record : h.envs env = some (.module {m with resources := [resource o method false]}))
    (live : h.objects method = some {fn with callable := true})
    (cleanup : Executes δ h (.invoke method (.call (.object o) [])) h₁ (.ok x)) :
    Runs δ h (automaticDisposal r env .sync pending) h₁ (.ok pending) :=
  .step (.readEnv record) (.step .resolve (synchronous_disposal r pending none live cleanup))

/-- The async branch suspends inside the module's automatic cleanup,
with separate success and failure paths on resumption. This concerns the
interface obligation, not whether ExecuteModule schedules that cleanup. -/
theorem async_module_resource {env : EnvId} {m : ModuleEnv} {fn : Cell}
    (pending : Completion)
    (record : h.envs env = some (.module {m with resources := [resource o method true]}))
    (live : h.objects method = some {fn with callable := true})
    (cleanup : Executes δ h (.invoke method (.call (.object o) [])) h₁ (.ok x))
    (ready : Runs δ h₁ (prepareAwait r x) h₂ (.ok i)) :
    Suspends δ h (automaticDisposal r env .async pending) h₂ (.awaitAt i) (resumeDispose r pending) :=
  .step (.readEnv record) (.step .resolve (asynchronous_disposal pending live cleanup ready))

end Checks.Interfaces

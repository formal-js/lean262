module

public import Ecma262.Runtime.IteratorTransformAudit.Prepare
public import Ecma262.Runtime.IteratorVisitAudit.Counter
public import Ecma262.Runtime.IteratorVisitAudit.Close

@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ArrayFrom (guarded)
open ObjectGrouping (collect run_collect run_guard)
open ArgumentAudit (syncMethod iteratorFrom stepValue run_syncMethod run_from run_take)
open ForOfAudit (fromObject run_direct)
open LazyFn (Yield resumeCounter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {δ : Dispatch} {v fn : Value} {n : Number}
    {obj : ObjectId} {it : IteratorRecord} {previous : Option Number}
    {pending : List LazyIterable} {active : Option IteratorRecord}

def flatten (δ : Dispatch) (r : Realm) : Value → Effect IteratorRecord
  | .object obj =>
    followed (syncMethod δ r (.object obj)) fun
      | none => fromObject δ obj
      | some f => iteratorFrom δ (.object obj) f
  | _ => failure .typeError

theorem run_flatten : run δ (getIteratorFlattenable r v false) = flatten δ r v := by
  cases v <;> try exact run_raise _
  case object o =>
    simp only [getIteratorFlattenable,Value.kind,ne_eq,not_true_eq_false,false_and,
      ite_false,Bind.bind,run_bind,run_syncMethod,flatten]
    apply congrArg (followed _)
    funext meth
    cases meth
    · simp only [run_bind,ArgumentAudit.run_object_required,ArgumentAudit.expectObject,
        followed_success,run_direct]
    · exact run_from _ _

def callback (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn v : Value)
    (n : Number) : Effect Value :=
  guarded δ r it (dispatchCall δ fn .undefined [v,.number n])

theorem run_callback :
    run δ (LazyFn.callback r it fn v n) = callback δ r it fn v n := by
  rw [LazyFn.callback,run_guard,run_call,callback]

/-- One suspension of map consumes at most one outer element. -/
def mapped (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (n : Number) : Effect Yield :=
  followed (stepValue δ r it) fun
    | none => success none
    | some x => followed (callback δ r it fn x n) fun value =>
      success (some (value,.map it fn (some n)))

theorem run_map :
    run δ (lazyStep r (.map it fn previous)) = mapped δ r it fn (resumeCounter previous) := by
  simp only [lazyStep,LazyFn.map,mapped,Bind.bind,run_bind,run_take]
  apply congrArg (followed _)
  funext val
  cases val <;> simp only [pure,run_done,run_bind,run_callback]

/-- Only a rejected item loops. The saved counter on a yield is the
counter supplied to the successful predicate call. -/
def test (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (n : Number) : Effect (Number ⊕ Yield) :=
  followed (stepValue δ r it) fun
    | none => success (.inr none)
    | some x => followed (callback δ r it fn x n) fun value =>
      if value.toBoolean r.options.web then success (.inr (some (x,.filter it fn (some n))))
      else success (.inl (n.add .one))

theorem run_filter :
    run δ (lazyStep r (.filter it fn previous)) =
      collect (test δ r it fn) (resumeCounter previous) := by
  apply run_collect
  intro k
  simp only [Bind.bind,run_bind,run_take,test]
  apply congrArg (followed _)
  funext val
  cases val <;> simp only [pure,run_done,run_bind,run_if,run_callback]

abbrev Inner := Number × Option IteratorRecord

/-- The mapped value and the call to open its iterator are both guarded
by the outer iterator. A failing inner step also closes only the outer.
An inner yield retains its current counter across the suspension. -/
def expand (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value) :
    Inner → Effect (Inner ⊕ Yield)
  | (n,none) =>
    followed (stepValue δ r it) fun
      | none => success (.inr none)
      | some x => followed (callback δ r it fn x n) fun value =>
        followed (guarded δ r it (flatten δ r value)) fun inner =>
          success (.inl (n,some inner))
  | (n,some current) =>
    followed (guarded δ r it (stepValue δ r current)) fun
      | none => success (.inl (n.add .one,none))
      | some x => success (.inr (some (x,.flatMap it fn n (some current))))

theorem run_flatMap :
    run δ (lazyStep r (.flatMap it fn n active)) =
      collect (expand δ r it fn) (n,active) := by
  apply run_collect
  rintro ⟨k,_|inner⟩
  all_goals
    simp only [Bind.bind,run_bind,run_take,run_guard,expand]
    apply congrArg (followed _)
    funext val
    cases val <;> simp only [pure,run_done,run_bind,run_callback,run_guard,run_flatten]

abbrev Queue := List LazyIterable × Option IteratorRecord

/-- Only the captured open method is called. Opening the next iterable
is delayed until a done result from the previous one. -/
def advance (δ : Dispatch) (r : Realm) : Queue → Effect (Queue ⊕ Yield)
  | ([],none) => success (.inr none)
  | (x::xs,none) =>
    followed (iteratorFrom δ (.object x.iterable) x.openMethod) fun it =>
      success (.inl (xs,some it))
  | (xs,some current) =>
    followed (stepValue δ r current) fun
      | none => success (.inl (xs,none))
      | some x => success (.inr (some (x,.concat xs (some current))))

theorem run_advance :
    run δ (lazyStep r (.concat pending active)) =
      collect (advance δ r) (pending,active) := by
  apply run_collect
  rintro ⟨xs,_|inner⟩
  · cases xs <;> simp only [Bind.bind,pure,run_bind,run_done,run_from,advance]
  · simp only [Bind.bind,run_bind,run_take,advance]
    apply congrArg (followed _)
    funext val
    cases val <;> exact run_done _

end Ecma262.Runtime.IteratorTransformAudit

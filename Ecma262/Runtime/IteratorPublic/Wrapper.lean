module

public import Ecma262.Runtime.IteratorPublic
public import Ecma262.Runtime.IteratorConstructors
public import Ecma262.Runtime.IteratorResumeAudit.Closure
public import Ecma262.Runtime.FunctionInvoke
public import Ecma262.Runtime.ForOfAudit.Head

@[expose] public section

namespace Ecma262.Runtime.IteratorPublic
open ReferenceRecords IteratorConstructors ArgumentAudit
open ForOfAudit (fromObject run_direct)
open IteratorResumeAudit (result run_result)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {initial r : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {recv v : Value}
    {args : List Value} {fn o : ObjectId} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- #sec-iterator.from permits string primitives. With no @@iterator
method, even such a string must pass the subsequent object check. -/
def acquire (δ : Dispatch) (r : Realm) (v : Value) : Effect IteratorRecord :=
  if v.kind = .object ∨ v.kind = .string then
    followed (syncMethod δ r v) fun
      | some fn => iteratorFrom δ v fn
      | none => followed (expectObject v) (fromObject δ)
  else failure .typeError

theorem run_acquire :
    run δ (getIteratorFlattenable r v true) = acquire δ r v := by
  unfold getIteratorFlattenable acquire
  split
  · rename_i bad
    rw [ite_eq_right (by simp_all)]
    exact run_raise _
  · rename_i good
    rw [ite_eq_left (by simp_all; grind)]
    simp only [Bind.bind,run_bind,run_syncMethod]
    apply congrArg (followed _)
    funext meth
    cases meth
    · simp only [run_bind,run_object_required,run_direct]
    · exact run_from _ _

def fromInput (δ : Dispatch) (r : Realm) (v : Value) : Effect Value :=
  followed (acquire δ r v) fun it =>
  followed (FunctionInvoke.test δ r (.object it.iterator) (.object r.iteratorConstructor)) fun already =>
    if already then success (.object it.iterator)
    else followed (allocate (wrapper r it)) fun obj => success (.object obj)

theorem run_fromSource : run δ (IteratorFn.fromSource r v) = fromInput δ r v := by
  simp only [IteratorFn.fromSource,fromInput,Bind.bind,pure,run_bind,run_acquire,FunctionInvoke.run_test,
    run_if,run_done,run_alloc,IteratorConstructors.wrapper]

def extract (v : Value) : Effect IteratorRecord :=
  followed (expectObject v) fun obj =>
  followed (objectSlot obj) fun cell =>
    match cell.wrappedIterator with
    | none => failure .typeError
    | some it => success it

theorem run_wrapped : run δ (IteratorFn.wrapped v) = extract v := by
  simp only [IteratorFn.wrapped,extract,Bind.bind,run_bind,run_object_required,run_read]
  apply congrArg (followed _)
  funext obj
  apply congrArg (followed _)
  funext c
  cases c.wrappedIterator <;> first | exact run_raise _ | exact run_done _

/-- Neither wrapper forwards arguments or validates the return value.
Only next uses the cached method. The lookup for return occurs on
each call and may change the heap before invocation or allocation. -/
def forward (δ : Dispatch) (r : Realm) (v : Value) (closing : Bool) : Effect Value :=
  followed (extract v) fun it =>
    if closing then
      followed (returnMethod δ r (.object it.iterator)) fun
        | some fn => dispatchCall δ (.object fn) (.object it.iterator) []
        | none => followed (result r .undefined true) fun obj => success (.object obj)
    else dispatchCall δ it.nextMethod (.object it.iterator) []

theorem run_next : run δ (IteratorFn.wrapNext v) = forward δ r v false := by
  simp only [IteratorFn.wrapNext,forward,Bool.false_eq_true,ite_false,Bind.bind,run_bind,
    run_wrapped,run_call]

theorem run_close (basic : Enumeration.ResultMethods δ) :
    run δ (IteratorFn.wrapReturn r v) = forward δ r v true := by
  simp only [IteratorFn.wrapReturn,forward,ite_true,Bind.bind,run_bind,run_wrapped,run_return]
  apply congrArg (followed _)
  funext it
  apply congrArg (followed _)
  funext fn
  cases fn <;> simp only [run_call,run_bind,run_result basic,pure,run_done]

def wrapMethod (closing : Bool) : IteratorConstructors.Method :=
  if closing then named .wrapper (lit "return") 0 (.eager .wrapReturn)
  else named .wrapper (lit "next") 0 (.eager .wrapNext)

def fromMethod := named .constructor (lit "from") 1 (.eager .fromSource)

theorem public_from (ins : Installed r h) :
    ∃ fn, Linked r h fromMethod fn ∧ ∀ recv args f out,
      (Runs dispatch h (publicCall r.iteratorConstructor (key "from") recv args) f out ↔
        ArrayPublic.observe r fn (fromInput dispatch r (argument args 0)) h f out) := by
  obtain ⟨fn,link⟩ := ins.methods fromMethod (by simp [catalog,fromMethod])
  exact ⟨fn,link,fun _ _ _ _ => observed ins link .here run_fromSource⟩

theorem public_wrapper (ins : Installed r h) (closing : Bool) :
    let m := wrapMethod closing
    ∃ fn, Linked r h m fn ∧ ∀ o, Path h m.prop r.wrapForValidIteratorProto o →
      ∀ recv args f out, (Runs dispatch h (publicCall o m.prop recv args) f out ↔
        ArrayPublic.observe r fn (forward dispatch r recv closing) h f out) := by
  intro m
  obtain ⟨fn,link⟩ := ins.methods m (by cases closing <;> simp [m,wrapMethod,catalog])
  refine ⟨fn,link,?_⟩
  cases closing
  · exact fun _ path _ _ _ _ => observed ins link path run_next
  · exact fun _ path _ _ _ _ => observed ins link path (run_close (fun _ _ _ _ _ => rfl))

end Ecma262.Runtime.IteratorPublic

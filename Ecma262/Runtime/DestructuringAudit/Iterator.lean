module

public import Ecma262.Runtime.DestructuringAudit.Targets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open ReferenceRecords ArgumentAudit
open IteratorRecord (Reply)

variable {δ : Dispatch} {r : Realm} {strict : Bool} {env : Option EnvId}
    {it : IteratorRecord} {h final : Heap}

abbrev Result := Reply Unit

/-- Elision issues at most one IteratorStep per comma, never
IteratorValue. An abrupt step closes the record without a return call. -/
def skip (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Nat → Effect Result
  | 0 => success (it,.ok ())
  | n + 1 =>
    if it.done then success (it,.ok ()) else
    inspect (stepObject δ r it) fun
      | .error err => success (it.finish,.error err)
      | .ok none => success (it.finish,.ok ())
      | .ok (some _) => skip δ r it n

theorem skip_done (it : IteratorRecord) (width : Nat) :
    skip δ r it.finish width = success (it.finish,.ok ()) := by
  cases width <;> rfl

private def skipping (r : Realm) (it : IteratorRecord) (xs : List Nat) : Program Result := do
  let mut current := it
  for _ in xs do
    if current.done then break
    let (next,out) ← current.step r
    if let .error err := out then return (next,.error err)
    current := next
  return (current,.ok ())

private theorem run_skipping (it : IteratorRecord) (xs : List Nat) :
    run δ (skipping r it xs) = skip δ r it xs.length := by
  induction xs generalizing it with
  | nil => exact run_done _
  | cons x xs ih =>
    simp only [skipping,List.forIn_cons,List.length_cons,skip]
    by_cases finished : it.done = true
    · simp only [finished,ite_true]; exact run_done _
    simp only [Bool.eq_false_iff.mpr finished,Bool.false_eq_true,ite_false,Bind.bind,Program.bind_assoc]
    rw [run_bind,run_step,reply,followed_inspect]
    congr 1
    funext out
    rcases out with err|(_|obj)
    · exact run_done _
    · exact (ih it.finish).trans (skip_done ..)
    · exact ih it

theorem run_elision (it : IteratorRecord) (n : Nat) :
    run δ (Destructuring.elision r it n) = skip δ r it n := by
  simp only [Destructuring.elision,Std.Legacy.Range.forIn_eq_forIn_range']
  have a := run_skipping (δ := δ) (r := r) it (List.range' 0 [:n].size 1)
  rw [List.length_range',show [:n].size = n by simp [Std.Legacy.Range.size]] at a
  rw [show [:n].size = n by simp [Std.Legacy.Range.size]]
  exact a

theorem elision_abrupt (width : Nat)
    (abrupt : Runs δ h (Destructuring.elision r it width) final (.ok (next,.error err))) :
    next = it.finish := by
  change run δ _ _ _ _ at abrupt
  rw [run_elision] at abrupt
  induction width generalizing h with
  | zero => obtain ⟨_,bad⟩ := abrupt; cases bad
  | succ n ih =>
    rw [skip] at abrupt
    split at abrupt
    · obtain ⟨_,bad⟩ := abrupt; cases bad
    · obtain ⟨mid,result,_,last⟩ := abrupt
      rcases result with err|(_|obj)
      · obtain ⟨_,eq⟩ := last
        cases eq; rfl
      · obtain ⟨_,bad⟩ := last; cases bad
      · exact ih last

/-- Supply undefined on exhaustion, including every subsequent read.
Only a yielded element keeps the record open. -/
def readValue (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect (Reply Value) :=
  if it.done then success (it,.ok .undefined)
  else inspect (stepValue δ r it) fun
    | .error err => success (it.finish,.error err)
    | .ok none => success (it.finish,.ok .undefined)
    | .ok (some v) => success (it,.ok v)

theorem run_readValue (it : IteratorRecord) :
    run δ (Destructuring.stepValue r it) = readValue δ r it := by
  unfold Destructuring.stepValue readValue
  split
  · exact run_done _
  simp only [Bind.bind,run_bind,run_stepValue,reply,followed_inspect]
  congr 1
  funext answer
  rcases answer with err|(_|v) <;> exact run_done _

/-- Prepare before IteratorStepValue, then evaluate the default and
store using the updated iterator. Preserve the record that was current
when each abrupt completion was produced. -/
def element (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (e : PatternElement) : Effect Result :=
  inspect (target δ r strict env e.target) fun
    | .error err => success (it,.error err)
    | .ok lhs =>
      followed (readValue δ r it) fun
        | (next,.error err) => success (next,.error err)
        | (next,.ok v) => inspect (receive δ r env e lhs v) fun out => success (next,out)

theorem run_element (it : IteratorRecord) (e : PatternElement) :
    run δ (Destructuring.iteratorElement r strict env it e) = element δ r strict env it e := by
  simp only [Destructuring.iteratorElement,element,Bind.bind,pure,run_inspect,run_prepare]
  congr 1
  funext answer
  cases answer with
  | error => exact run_done _
  | ok lhs =>
    rw [run_bind,run_readValue]
    congr 1
    funext pair
    rcases pair with ⟨updated,err|v⟩
    · exact run_done _
    · rw [run_inspect]
      erw [run_receive]
      simp only [run_done]

def returnMethod (δ : Dispatch) (it : IteratorRecord) : Effect (Option ObjectId) :=
  followed (method δ it.iterator (.get (key "return") (.object it.iterator))) fun
    | .undefined | .null => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

def cleanup (δ : Dispatch) (it : IteratorRecord) : Effect (Option Value) :=
  followed (returnMethod δ it) fun
    | none => success none
    | some fn => followed (dispatchCall δ (.object fn) (.object it.iterator) [])
        fun answer => success (some answer)

theorem run_returnMethod (it : IteratorRecord) :
    run δ (getMethod r (.object it.iterator) (key "return")) = returnMethod δ it := by
  simp only [getMethod,getV,returnMethod,Bind.bind,pure,Program.bind_assoc,run_bind,
    run_object,objectFor,followed_success,run_invoke]
  congr 1
  funext fn
  cases fn <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [run_bind,run_read,run_if,run_done,run_raise]

def finish (δ : Dispatch) (answer : Result) : Effect Unit := fun h final out =>
  if answer.1.done then final = h ∧ out = answer.2
  else ∃ inner, cleanup δ answer.1 h final inner ∧ out = IteratorRecord.closeDecision answer.2 inner

theorem run_finish (answer : Result) :
    run δ (Destructuring.finishIterator r answer) = finish δ answer := by
  unfold Destructuring.finishIterator
  split
  · rename_i done
    funext h final out
    rw [finish,ite_eq_left done]
    exact propext EnvironmentRecords.finish_iff
  · rename_i openIt
    let inner : Program (Option Value) := do
      let some fn ← getMethod r (.object answer.1.iterator) (key "return") | return none
      return some (← call (.object fn) (.object answer.1.iterator))
    have result : run δ inner = cleanup δ answer.1 := by
      simp only [inner,cleanup,Bind.bind,pure,run_bind,run_returnMethod]
      congr 1
      funext f
      cases f <;> simp only [run_bind,run_call,run_done]
    change run δ (Program.bind inner.capture fun v =>
      Program.endWith (IteratorRecord.closeDecision answer.2 v)) = _
    rw [run_inspect,result]
    funext h final out
    rw [finish,ite_eq_right openIt]
    apply propext
    simp only [inspect,run,EnvironmentRecords.finish_iff]
    constructor
    · rintro ⟨_,_,run,rfl,rfl⟩
      exact ⟨_,run,rfl⟩
    · rintro ⟨_,run,rfl⟩
      exact ⟨_,_,run,rfl,rfl⟩

theorem close_throw (openIt : it.done = false) (reason : Value) :
    Runs δ h (Destructuring.finishIterator r (it,.error (.thrown reason))) final out ↔
      (∃ inner, cleanup δ it h final inner) ∧ out = .error (.thrown reason) := by
  change run δ _ _ _ _ ↔ _
  rw [run_finish]
  simp [finish,openIt,IteratorRecord.closeDecision]

theorem close_return (openIt : it.done = false) (v : Value)
    (failed : cleanup δ it h final (.error err)) :
    Runs δ h (Destructuring.finishIterator r (it,.error (.returned v))) final (.error err) := by
  change run δ _ _ _ _
  rw [run_finish]
  simp only [finish,openIt,Bool.false_eq_true,ite_false]
  exact ⟨_,failed,rfl⟩

theorem elision_no_close (width : Nat)
    (abrupt : Runs δ h (Destructuring.elision r it width) final (.ok (next,.error err))) :
    Runs δ final (Destructuring.finishIterator r (next,.error err)) after out ↔
      after = final ∧ out = .error err := by
  rw [elision_abrupt width abrupt]
  exact EnvironmentRecords.finish_iff

end Ecma262.Runtime.DestructuringAudit

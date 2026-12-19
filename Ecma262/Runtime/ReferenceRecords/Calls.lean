module

public import Ecma262.Runtime.ReferenceRecords.Operators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap}

def receiver : Operand → Effect Value
  | .value _ => success .undefined
  | .ref ⟨.property base _ recv,_⟩ => success (recv.getD base)
  | .ref ⟨.binding i _,_⟩ => fun h final out =>
    ∃ e, h.envs i = some e ∧ final = h ∧ out = .ok e.withBaseObject
  | .ref ⟨.unresolved _,_⟩ => unavailable

theorem run_receiver (source : Operand) : run δ (callReceiver source) = receiver source := by
  rcases source with v|⟨(_|⟨i,n⟩|_),s⟩
  · exact run_done _
  · exact run_missing
  · funext h final out
    simp only [run,callReceiver,Bind.bind,pure,EnvironmentRecords.read_iff,receiver]
    exact propext (exists_congr fun _ => and_congr_right fun _ => EnvironmentRecords.finish_iff)
  · exact run_done _

def slot (test : Cell → Bool) : Value → Effect Bool
  | .object obj => followed (objectSlot obj) fun cell => success (test cell)
  | _ => success false

theorem run_callable (fn : Value) : run δ (isCallable fn) = slot Cell.callable fn := by
  cases fn <;> simp only [isCallable,slot,Bind.bind,pure,run_bind,run_done,run_read]

theorem run_constructor (ctor : Value) : run δ (isConstructor ctor) = slot Cell.constructor ctor := by
  cases ctor <;> simp only [isConstructor,slot,Bind.bind,pure,run_bind,run_done,run_read]

def releaseFrame : Effect Unit := fun h final out =>
  final = {h with contexts := releaseTop h.contexts} ∧ out = .ok ()

private def Replaced : {α : Type} → Command α → Effect α
  | _, .replaceContexts stack => fun h final out => final = {h with contexts := stack} ∧ out = .ok ()
  | _, _ => fun _ _ _ => True

private theorem replaced {cmd : Command α} (step : Executes δ h cmd final out) :
    Replaced cmd h final out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem run_prepare : run δ prepareForTailCall = releaseFrame := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases tail with
      | step update done => cases done; exact replaced update
  · rintro ⟨rfl,rfl⟩
    exact .step .contexts (.step .replaceContexts .done)

def dispatchCall (δ : Dispatch) (fn recv : Value) (args : List Value) : Effect Value :=
  match fn with
  | .object obj =>
    followed (objectSlot obj) fun c =>
    if c.callable then method δ obj (.call recv args) else failure .typeError
  | _ => failure .typeError

theorem run_call (fn recv : Value) (args : List Value) :
    run δ (call fn recv args) = dispatchCall δ fn recv args := by
  cases fn <;> first | exact run_raise _ | skip
  simp only [call,dispatchCall,Bind.bind,run_bind,run_read]
  congr 1
  funext cell
  cases test : cell.callable <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact run_raise _
  · exact run_invoke _ _

/-- The receiver precedes argument evaluation, which itself precedes the
callability check. Only a successful check permits releasing the caller’s resources. -/
theorem run_evaluateCall (fn : Value) (source : Operand) (args : Arguments) (tail : Bool) :
    run δ (evaluateCall fn source args tail) =
      followed (receiver source) fun recv =>
      followed (run δ args) fun actual =>
      followed (slot Cell.callable fn) fun ok =>
        if ok then followed (if tail then releaseFrame else success ()) fun _ =>
          dispatchCall δ fn recv actual
        else failure .typeError := by
  simp only [evaluateCall,Bind.bind,run_bind,run_receiver,run_callable,run_if,run_raise,
    run_prepare,run_call]
  congr 1
  funext recv
  congr 1
  funext actual
  congr 1
  funext ok
  cases ok <;> cases tail <;> simp only [Bool.false_eq_true,ite_false,ite_true,followed_success]

def invokeConstructor (δ : Dispatch) (ctor : Value) (actual : List Value)
    (target : Option ObjectId) : Effect ObjectId :=
  match ctor with
  | .object c => method δ c (.construct actual (target.getD c))
  | _ => failure .typeError

theorem run_construct (ctor : Value) (actual : List Value) (target : Option ObjectId) :
    run δ (Program.bind (requireObject ctor) (fun c => construct c actual target)) =
      invokeConstructor δ ctor actual target := by
  cases ctor <;> first | exact run_raise _ | exact run_invoke _ _

theorem run_evaluateNew (expr : Evaluation) (args : Arguments) :
    run δ (evaluateNew r expr args) =
      followed (evaluateValue δ r expr) fun ctor =>
      followed (run δ args) fun actual =>
      followed (slot Cell.constructor ctor) fun ok =>
        if ok then followed (invokeConstructor δ ctor actual none) fun o => success (.object o)
        else failure .typeError := by
  simp only [evaluateNew,Bind.bind,pure,run_bind,run_eval,run_constructor,run_if,run_raise,
    run_done,construct,run_invoke]
  congr 1
  funext ctor
  congr 1
  funext actual
  congr 1
  funext ok
  cases ok
  · rfl
  cases ctor <;> simp only [invokeConstructor,requireObject,run_done,run_raise,followed_failure,
    followed_success] <;> rfl

end Ecma262.Runtime.ReferenceRecords

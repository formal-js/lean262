module

public import Ecma262.Runtime.GeneratorAudit.Drive

@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ArrayIteration (presentation presentation_iff)

def thrown (v : Value) : Effect Value := fun h f out => f = h ∧ out = .error (.thrown v)

theorem throw_iff (v : Value) : run δ (.fail (.thrown v)) = thrown v := by
  funext h f o
  exact propext EnvironmentRecords.finish_iff

def finish (r : Realm) : Completion → Effect Value
  | .normal _ => presentation r .undefined true
  | .returnValue v => presentation r v true
  | .throw e => thrown e
  | _ => unavailable

theorem finish_iff (r : Realm) (result : Completion) :
    run dispatch (finishedGenerator r result) = finish r result := by
  cases result <;> first | exact presentation_iff _ _ _ | exact throw_iff _ | exact run_missing

def deliver (r : Realm) (g : ObjectId) : GeneratorResult → Effect Value
  | .paused (.yielding v) => followed (put g .suspendedYield) fun _ => success v
  | .paused (.awaitAt _) => unavailable
  | .finish result => followed (put g .completed) fun _ => finish r result

def entered (δ : Dispatch) (r : Realm) (g : ObjectId) (input : Outcome Value) : Effect Value :=
  followed (put g .executing) fun _ => followed (drive δ g input) (deliver r g)

theorem context_iff (r : Realm) (g : ObjectId) (input : Outcome Value) :
    run dispatch (resumeGeneratorContext r g input) = entered dispatch r g input := by
  simp only [resumeGeneratorContext,Bind.bind,run_bind,state,resume,entered]
  congr 1
  funext u
  congr 1
  funext result
  cases result with
  | finish x => simp only [deliver,run_bind,state,finish_iff]
  | paused p => cases p <;> simp only [deliver,run_bind,state,pure,run_done,run_missing]

def validate (brand : Option JSString) : Value → Effect (ObjectId × GeneratorState)
  | .object g => followed (objectSlot g) fun c =>
    match c.generatorSlots with
    | none => failure .typeError
    | some s => if s.asynchronous || s.brand != brand || s.state == .executing then
        failure .typeError
      else success (g,s.state)
  | _ => failure .typeError

theorem validation (recv : Value) (brand : Option JSString) :
    run δ (generatorValidate recv brand) = validate brand recv := by
  cases recv <;> try exact run_raise _
  rename_i g
  simp only [generatorValidate,validate,Bind.bind,run_bind,run_read]
  congr 1
  funext cell
  cases cell.generatorSlots with
  | none => exact run_raise _
  | some s =>
    dsimp only
    split
    · exact run_raise _
    · exact run_done _

def closed (r : Realm) (v : Value) : GeneratorMethod → Effect Value
  | .next => presentation r .undefined true
  | .returnValue => presentation r v true
  | .throwValue => thrown v

def skip (r : Realm) (g : ObjectId) (v : Value) (op : GeneratorMethod) : Effect Value :=
  followed (put g .completed) fun _ => followed (discard g) fun _ => closed r v op

/-- The shared state type has a drainingQueue constructor used by async
generators only. The equation also describes the runtime for a malformed
synchronous cell with this state. No such state is produced here. -/
def transition (δ : Dispatch) (r : Realm) (op : GeneratorMethod) (v : Value)
    (g : ObjectId) (st : GeneratorState) : Effect Value :=
  match st, op with
  | .completed, _ => closed r v op
  | .suspendedStart, .returnValue | .suspendedStart, .throwValue => skip r g v op
  | _, _ => entered δ r g (op.input v)

def applyTo (δ : Dispatch) (r : Realm) (op : GeneratorMethod) (recv v : Value)
    (brand : Option JSString := none) : Effect Value :=
  followed (validate brand recv) (fun (g,st) => transition δ r op v g st)

def branded (r : Realm) (op : GeneratorMethod) (recv v : Value) (brand : Option JSString) :=
  match op with
  | .next => generatorResume r recv v brand
  | .returnValue => generatorResumeAbrupt r recv (.ok v) brand
  | .throwValue => generatorResumeAbrupt r recv (.error v) brand

theorem branded_iff (r : Realm) (op : GeneratorMethod) (recv v : Value) (brand : Option JSString) :
    run dispatch (branded r op recv v brand) = applyTo dispatch r op recv v brand := by
  cases op <;>
    simp only [branded,generatorResume,generatorResumeAbrupt,Bind.bind,run_bind,validation,applyTo] <;>
    congr 1 <;> funext x <;> rcases x with ⟨g,st⟩ <;> cases st <;>
    first | exact context_iff _ _ _
          | exact presentation_iff _ _ _
          | exact throw_iff _
          | simp [transition,skip,closed,state,release,run_bind,run_done,throw_iff,pure]
  have third := presentation_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) r v true
  simp only [Bind.bind,pure,run_bind,run_done] at third
  simp only [third]

theorem method_iff (r : Realm) (op : GeneratorMethod) (recv v : Value) :
    run dispatch (generatorMethod r op recv v) = applyTo dispatch r op recv v := by
  rw [← branded_iff]
  cases op <;> rfl

end Ecma262.Runtime.GeneratorAudit

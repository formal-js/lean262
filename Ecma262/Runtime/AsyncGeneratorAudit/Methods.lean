module

public import Ecma262.Runtime.AsyncGeneratorAudit.Ordering
public import Ecma262.Runtime.PromiseAudit.States.Delivery

@[expose] public section

namespace Ecma262.Runtime.AsyncGeneratorAudit
open ReferenceRecords
open AsyncGenerator (Phase)
open ArgumentAudit (followed_assoc)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {g id : ObjectId}
  {c : Cell} {s : GeneratorSlots} {op : GeneratorMethod} {v : Value}
  {cap : PromiseCapability} {q : List GeneratorRequest} {req : GeneratorRequest}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

def validates (brand : Option JSString) (h : Heap) : Value → Option (Outcome Unit)
  | .object obj => (h.objects obj).map fun c =>
    match c.generatorSlots with
    | some slots => if slots.asynchronous && slots.brand == brand then .ok ()
      else .error (.fault .typeError)
    | none => .error (.fault .typeError)
  | _ => some (.error (.fault .typeError))

theorem validate_iff (brand : Option JSString) (recv : Value) :
    Runs δ h (asyncGeneratorValidate recv brand) f out ↔
      f = h ∧ validates brand h recv = some out := by
  cases recv with
  | object obj =>
    change run _ _ _ _ _ ↔ _
    simp only [asyncGeneratorValidate,Bind.bind,run_bind,run_read,validates,followed,objectSlot]
    cases live : h.objects obj with
    | none => simp
    | some cell =>
      simp [and_assoc]
      cases cell.generatorSlots with
      | none => simp [run_raise,ReferenceRecords.failure,eq_comm]
      | some s =>
        simp only [run_if,pure,run_done,run_raise]
        split <;> simp [ReferenceRecords.failure,success,eq_comm]
  | _ => exact (ArrayInstances.done_iff.trans (by simp [validates,eq_comm]))

def submit (r : Realm) (g : ObjectId) (op : GeneratorMethod) (v : Value)
    (cap : PromiseCapability) : Program Unit :=
  match op with
  | .next => AsyncGenerator.next r g v cap
  | .returnValue => AsyncGenerator.returnValue r g v cap
  | .throwValue => AsyncGenerator.throwValue r g v cap

def active (state : GeneratorState) := state = .drainingQueue ∨ state = .executing

/-- All three methods accept reentry during execution and draining.
After capability creation a busy generator permits exactly one action,
appending at the back, with neither resume nor immediate settlement. -/
theorem busy (atG : At h g c s) (state : active s.state) :
    TemplateAudit.Exact δ h (submit r g op v cap)
      (store h g c {s with queue := s.queue ++ [⟨op,v,cap⟩]}) () := by
  intro endHeap out
  have appended := stored h g c {s with queue := s.queue ++ [⟨op,v,cap⟩]}
  cases op with
  | next =>
    simp only [submit,AsyncGenerator.next,Bind.bind,ProxyAudit.exact_bind atG.get]
    rcases state with st|st <;>
      simp only [st,show (GeneratorState.drainingQueue == .completed) = false by decide,
        show (GeneratorState.executing == .completed) = false by decide,Bool.false_eq_true,
        ite_false,ProxyAudit.exact_bind (atG.enqueue _ _ _)] <;> exact ArrayInstances.done_iff
  | returnValue =>
    simp only [submit,AsyncGenerator.returnValue,Bind.bind,ProxyAudit.exact_bind (atG.enqueue _ _ _),
      ProxyAudit.exact_bind appended.get]
    rcases state with st|st <;> simp only [st] <;> exact ArrayInstances.done_iff
  | throwValue =>
    simp only [submit,AsyncGenerator.throwValue,Bind.bind,ProxyAudit.exact_bind atG.get]
    rcases state with st|st <;>
      simp only [st,beq_iff_eq,reduceCtorEq,ite_false,Bool.or_eq_true,false_or,
        ProxyAudit.exact_bind (atG.enqueue _ _ _)] <;> exact ArrayInstances.done_iff


def requests (δ : Dispatch) (r : Realm) (op : GeneratorMethod) (recv v : Value) : Effect Value :=
  followed (PromiseAudit.capability δ r (.object r.promiseConstructor)) fun cap =>
    fun h f out => ∃ result, validates none h recv = some result ∧
      match result with
      | .error err =>
        followed (run δ (thrownValue r err)) (fun reason =>
          followed (dispatchCall δ (.object cap.reject) .undefined [reason])
            fun _ => success (.object cap.promise)) h f out
      | .ok _ => match recv with
        | .object g => followed (run δ (submit r g op v cap))
            (fun _ => success (.object cap.promise)) h f out
        | _ => False

theorem run_request (op : GeneratorMethod) (recv v : Value) :
    run δ (asyncGeneratorMethod r op recv v) = requests δ r op recv v := by
  simp only [asyncGeneratorMethod,newIntrinsicCapability,requests,Bind.bind,run_bind,
    PromiseAudit.run_capability]
  apply congrArg (followed _)
  funext cap
  rw [←run_bind,ArgumentAudit.run_inspect]
  funext h f out
  apply propext
  simp only [ArgumentAudit.inspect,run,validate_iff,and_assoc]
  rw [exists_comm]
  apply exists_congr
  intro result
  rw [exists_eq_left]
  apply and_congr_right
  intro valid
  cases result with
  | error err =>
    change run _ _ _ _ _ ↔ _
    simp only [ifAbruptRejectPromise,Bind.bind,pure,run_bind,run_call,run_done]
  | ok u =>
    cases recv <;> try (simp [validates] at valid)
    cases op <;>
      change run _ _ _ _ _ ↔ _ <;>
      simp only [ifAbruptRejectPromise,pure,run_bind,run_done,submit]

theorem busy_after_creation (atG : At m g c s) (async : s.asynchronous = true)
    (brand : s.brand = none) (state : active s.state)
    (made : Runs δ h (newIntrinsicCapability r) m (.ok cap)) :
    Runs δ h (asyncGeneratorMethod r op (.object g) v)
      (store m g c {s with queue := s.queue ++ [⟨op,v,cap⟩]}) (.ok (.object cap.promise)) := by
  change run _ _ _ _ _
  rw [run_request,requests]
  change run _ (newPromiseCapability r (.object r.promiseConstructor)) _ _ _ at made
  rw [PromiseAudit.run_capability] at made
  refine .inl ⟨m,cap,made,.ok (),?_,.inl ⟨_,(),(busy atG state).run,rfl,rfl⟩⟩
  simp [validates,atG.live,atG.slots,async,brand]

/-- The target cannot be validated until its result promise exists. On
failure the new capability is rejected, yielding the promise itself. -/
theorem invalid_after_creation {recv : Value} {err : ObjectId}
    (made : Runs δ h (newIntrinsicCapability r) m (.ok cap))
    (bad : validates none m recv = some (.error (.fault .typeError))) (free : m.objects err = none)
    (rejected : Runs δ (m.set err (errorCell (r.errorProto (.native .typeError))))
      (call (.object cap.reject) .undefined [.object err]) f (.ok .undefined)) :
    Runs δ h (asyncGeneratorMethod r op recv v) f (.ok (.object cap.promise)) := by
  change run _ _ _ _ _
  rw [run_request,requests]
  change run _ (newPromiseCapability r (.object r.promiseConstructor)) _ _ _ at made
  rw [PromiseAudit.run_capability] at made
  change run _ _ _ _ _ at rejected
  rw [run_call] at rejected
  exact .inl ⟨m,cap,made,_,bad,.inl ⟨_,.object err,.step (.alloc free) .done,
    .inl ⟨_,_,rejected,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.AsyncGeneratorAudit

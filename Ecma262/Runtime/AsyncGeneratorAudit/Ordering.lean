module

public import Ecma262.Runtime.AsyncGeneratorAudit.Drain
public import Ecma262.Runtime.GeneratorFunctionsDispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

variable {reject : Bool} {reply : Except Value Value} {phase : Phase}

/-- Non-return requests never enter AwaitReturn, and any supplied
argument of next is replaced by undefined during draining. -/
inductive Immediate : GeneratorRequest → Except Value Value → Prop
  | next : Immediate ⟨.next,x,k⟩ (.ok .undefined)
  | throwValue : Immediate ⟨.throwValue,x,k⟩ (.error x)

def proceed (δ : Dispatch) (r : Realm) (g : ObjectId) (c : Cell)
    (s : GeneratorSlots) (q : List GeneratorRequest) (cap : PromiseCapability)
    (answer : Except Value Value) : Effect Unit := fun h =>
  followed (settle δ r cap answer true) (fun _ m => Flow δ r g m .drain)
    (store h g c {s with queue := q})

private theorem immediate_step (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = req :: q) (kind : Immediate req reply) :
    transfer δ r g .drain h f out ↔
      followed (settle δ r req.capability reply true) (fun _ => success (.inl .drain))
        (store h g c {s with queue := q}) f out := by
  rw [transfer_at atG valid,draining,head]
  cases kind <;> rfl

theorem immediate (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = req :: q) (kind : Immediate req reply) :
    Flow δ r g h .drain f out ↔ proceed δ r g c s q req.capability reply h f out := by
  constructor
  · intro steps
    cases steps with
    | pause one =>
      rw [immediate_step atG valid head kind] at one
      simp [followed,success] at one
    | fail one =>
      rw [immediate_step atG valid head kind,followed_error] at one
      rcases one with bad|⟨_,_,_,_,bad⟩
      · exact .inr ⟨_,bad,rfl⟩
      · contradiction
    | advance one more =>
      rw [immediate_step atG valid head kind,followed_ok] at one
      obtain ⟨_,_,step,rfl,eq⟩ := one
      cases eq
      exact .inl ⟨_,(),step,more⟩
  · rintro (⟨_,_,step,more⟩|⟨_,step,rfl⟩)
    · refine .advance ?_ more
      rw [immediate_step atG valid head kind]
      exact .inl ⟨_,(),step,rfl,rfl⟩
    · apply Flow.fail
      rw [immediate_step atG valid head kind]
      exact .inr ⟨_,step,rfl⟩

def response (reject : Bool) (x : Value) : Except Value Value :=
  if reject then .error x else .ok x

/-- Fulfillment and rejection remove the same first request and run
DrainQueue on exactly the heap left by its resolution. -/
theorem reaction (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = req :: q) :
    Runs dispatch h (generatorAwaitReturnReaction r g reject v) f out ↔
    followed (proceed dispatch r g c s q req.capability (response reject v))
      (fun _ => success .undefined) h f out := by
  simp only [generatorAwaitReturnReaction,Bind.bind,ProxyAudit.exact_bind atG.get,
    beq_iff_eq,valid,ite_true]
  change run _ _ _ _ _ ↔ _
  have completed : run dispatch
      (asyncGeneratorCompleteStep r g (response reject v) true) h =
      settle dispatch r req.capability (response reject v) true
        (store h g c {s with queue := q}) := by
    funext last result
    exact propext (atG.settled head _ _)
  have drain : run dispatch (asyncGeneratorDrainQueue r g) =
      fun m => Flow dispatch r g m .drain := by
    funext start last result
    exact propext drain_iff
  simp only [pure,run_bind,run_done,drain]
  have assoc := followed_assoc (settle dispatch r req.capability (response reject v) true)
    (fun _ m => Flow dispatch r g m .drain) (fun _ => success Value.undefined)
  change _ ↔ followed (followed _ _) _
    (store h g c {s with queue := q}) f out
  rw [assoc]
  unfold response at completed ⊢
  simp only [followed,completed]


def failurePath (δ : Dispatch) (r : Realm) (g : ObjectId) (err : Abrupt) : Effect Unit :=
  followed (run δ (thrownValue r err)) fun reason =>
  followed (pop δ r g (.error reason)) fun _ m => Flow δ r g m .drain

/-- If and only if the awaited value was successfully handed to
PromiseResolve, suspend with both handlers registered. A synchronous
exception is converted to a reason and the *current* head rejected
before proceeding, without installing those handlers. -/
theorem await_cases (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,v,cap⟩ :: q) :
    Flow δ r g h .awaitReturn f out ↔
      (∃ m p, PromiseAudit.promise δ r r.promiseConstructor v h m (.ok p) ∧
        subscribe δ r g p m f (.ok (.inr ())) ∧ out = .ok ()) ∨
      (∃ m err, PromiseAudit.promise δ r r.promiseConstructor v h m (.error err) ∧
        failurePath δ r g err m f out) := by
  constructor
  · intro flow
    cases flow with
    | pause one =>
      rw [await_at atG valid head] at one
      obtain ⟨m,report,before,after⟩ := one
      cases report with
      | ok p => exact .inl ⟨m,p,before,after,rfl⟩
      | error e => simp [followed,success] at after
    | fail one =>
      rw [await_at atG valid head] at one
      obtain ⟨m,report,before,after⟩ := one
      cases report with
      | ok p => simp [subscribe] at after
      | error e =>
        refine .inr ⟨m,e,before,?_⟩
        rw [failurePath,followed_error]
        rcases followed_error.mp after with bad|⟨n,val,good,later⟩
        · exact .inl bad
        rcases followed_error.mp later with bad|⟨_,_,_,_,bad⟩
        · exact .inr ⟨_,_,good,.inr ⟨_,bad,rfl⟩⟩
        · contradiction
    | advance one tail =>
      rw [await_at atG valid head] at one
      obtain ⟨m,report,before,after⟩ := one
      cases report with
      | ok p => simp [subscribe] at after
      | error e =>
        obtain ⟨_,_,convert,rest⟩ := followed_ok.mp after
        obtain ⟨_,_,complete,rfl,eq⟩ := followed_ok.mp rest
        cases eq
        exact .inr ⟨_,_,before,.inl ⟨_,_,convert,.inl ⟨_,(),complete,tail⟩⟩⟩
  · rintro (⟨_,_,resolved,sub,rfl⟩|⟨_,_,failed,rest⟩)
    · apply Flow.pause
      rw [await_at atG valid head]
      exact ⟨_,_,resolved,sub⟩
    rcases rest with ⟨_,_,convert,more⟩|⟨_,throwing,rfl⟩
    · rcases more with ⟨_,_,settled,tail⟩|⟨_,threw,rfl⟩
      · refine .advance ?_ tail
        rw [await_at atG valid head]
        exact ⟨_,_,failed,.inl ⟨_,_,convert,.inl ⟨_,(),settled,rfl,rfl⟩⟩⟩
      · apply Flow.fail
        rw [await_at atG valid head]
        exact ⟨_,_,failed,.inl ⟨_,_,convert,.inr ⟨_,threw,rfl⟩⟩⟩
    · apply Flow.fail
      rw [await_at atG valid head]
      exact ⟨_,_,failed,.inr ⟨_,throwing,rfl⟩⟩

end Ecma262.Runtime.AsyncGeneratorAudit

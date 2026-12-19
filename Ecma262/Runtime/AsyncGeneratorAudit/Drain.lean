module

public import Ecma262.Runtime.AsyncGeneratorAudit.Await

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

variable {phase : Phase}

/-- An empty queue completes, a return starts awaiting without a pop,
and next and throw settle the removed head. A normal request's supplied
value is discarded during draining. -/
def draining (δ : Dispatch) (r : Realm) (h : Heap) (g : ObjectId) (c : Cell)
    (s : GeneratorSlots) : Heap → Outcome Result → Prop :=
  match s.queue with
  | [] => fun f out => f = store h g c {s with state := .completed} ∧ out = .ok (.inr ())
  | ⟨.returnValue,_,_⟩ :: _ => success (.inl .awaitReturn) h
  | ⟨.next,_,cap⟩ :: tail =>
    followed (settle δ r cap (.ok .undefined) true) (fun _ => success (.inl .drain))
      (store h g c {s with queue := tail})
  | ⟨.throwValue,v,cap⟩ :: tail =>
    followed (settle δ r cap (.error v) true) (fun _ => success (.inl .drain))
      (store h g c {s with queue := tail})

def transfer (δ : Dispatch) (r : Realm) (g : ObjectId) (phase : Phase) : Effect Result :=
  fun h f out => ∃ c s, At h g c s ∧ s.state = .drainingQueue ∧
    match phase with
    | .drain => draining δ r h g c s f out
    | .awaitReturn => ∃ v cap q, s.queue = ⟨.returnValue,v,cap⟩ :: q ∧ waiting δ r g v h f out

private theorem pop_more (atG : At h g c s) (head : s.queue = req :: q)
    (answer : Except Value Value) :
    Runs dispatch h (Program.bind (asyncGeneratorCompleteStep r g answer true)
      (fun _ => .done (Sum.inl Phase.drain : Result))) f out ↔
    followed (settle dispatch r req.capability answer true) (fun _ => success (.inl .drain))
      (store h g c {s with queue := q}) f out := by
  change run _ _ _ _ _ ↔ _
  rw [run_bind,run_done]
  have eq : run dispatch (asyncGeneratorCompleteStep r g answer true) h =
      settle dispatch r req.capability answer true (store h g c {s with queue := q}) := by
    funext last reply
    exact propext (atG.settled head _ _)
  simp only [followed,eq]

private theorem step_at (atG : At h g c s) :
    Runs dispatch h (AsyncGenerator.queueStep r g phase) f out ↔
    s.state = .drainingQueue ∧
    match phase with
    | .drain => draining dispatch r h g c s f out
    | .awaitReturn => ∃ v cap q, s.queue = ⟨.returnValue,v,cap⟩ :: q ∧
        waiting dispatch r g v h f out := by
  simp only [AsyncGenerator.queueStep,Bind.bind,ProxyAudit.exact_bind atG.get,beq_iff_eq]
  by_cases valid : s.state = .drainingQueue
  · simp only [valid,ite_true,true_and]
    cases phase with
    | awaitReturn =>
      rcases eq : s.queue with _|⟨⟨(_|_|_),v,cap⟩,qs⟩ <;>
        simp [EnvironmentRecords.no_required]
      exact Iff.of_eq (congrFun (congrFun (congrFun (run_await _) h) f) out)
    | drain =>
      unfold draining
      rcases eq : s.queue with _|⟨⟨(_|_|_),v,cap⟩,qs⟩
      · simp only [List.head?_nil,ProxyAudit.exact_bind (atG.setState _),eq]
        exact ArrayInstances.done_iff
      · exact pop_more atG eq _
      · exact ArrayInstances.done_iff
      · exact pop_more atG eq _
  · simp only [valid,ite_false,false_and]
    simp [EnvironmentRecords.no_required]

theorem step_iff :
    Runs dispatch h (AsyncGenerator.queueStep r g phase) f out ↔
    transfer dispatch r g phase h f out := by
  constructor
  · intro step
    have found : ∃ c s, At h g c s := by
      unfold AsyncGenerator.queueStep at step
      obtain ⟨_,_,start,_⟩ := Conventions.steps_iff.mp step
      obtain ⟨_,_,atG,_⟩ := slots_iff.mp start
      exact ⟨_,_,atG⟩
    obtain ⟨_,_,atG⟩ := found
    exact ⟨_,_,atG,(step_at atG).mp step⟩
  · rintro ⟨_,_,atG,rest⟩
    exact (step_at atG).mpr rest

/-- A finite execution follows the current heap, never a frozen list of
requests. The continuation may see arbitrary callback writes. -/
inductive Flow (δ : Dispatch) (r : Realm) (g : ObjectId) :
    Heap → Phase → Heap → Outcome Unit → Prop
  | pause (stop : transfer δ r g a h₀ f₀ (.ok (.inr u))) : Flow δ r g h₀ a f₀ (.ok u)
  | fail (bad : transfer δ r g a h₀ f₀ (.error err)) : Flow δ r g h₀ a f₀ (.error err)
  | advance (one : transfer δ r g a h₀ m₀ (.ok (.inl b))) (tail : Flow δ r g m₀ b f₀ out) :
      Flow δ r g h₀ a f₀ out

theorem flow_iff :
    Repeats dispatch h phase (AsyncGenerator.queueStep r g) f out ↔
      Flow dispatch r g h phase f out := by
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun before a after result =>
      Flow dispatch r g before a after result) ?_ ?_ ?_ steps
    · intro _ _ _ _ step; exact .pause (step_iff.mp step)
    · intro _ _ _ _ step; exact .fail (step_iff.mp step)
    · intro _ _ _ _ _ _ step tail; exact .advance (step_iff.mp step) tail
  · intro flow
    induction flow with
    | pause step => exact .stop (step_iff.mpr step)
    | fail step => exact .abrupt (step_iff.mpr step)
    | advance step _ ih => exact .more (step_iff.mpr step) ih

theorem drain_iff :
    Runs dispatch h (asyncGeneratorDrainQueue r g) f out ↔ Flow dispatch r g h .drain f out :=
  Conventions.repeat_iff.trans flow_iff

theorem await_iff :
    Runs dispatch h (asyncGeneratorAwaitReturn r g) f out ↔ Flow dispatch r g h .awaitReturn f out :=
  Conventions.repeat_iff.trans flow_iff


theorem transfer_at (atG : At h g c s) (valid : s.state = .drainingQueue) :
    transfer δ r g .drain h f out ↔ draining δ r h g c s f out := by
  constructor
  · rintro ⟨_,_,other,_,step⟩
    obtain ⟨rfl,rfl⟩ := atG.unique other
    exact step
  · exact fun step => ⟨c,s,atG,valid,step⟩

theorem await_at (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,v,cap⟩ :: q) :
    transfer δ r g .awaitReturn h f out ↔ waiting δ r g v h f out := by
  constructor
  · rintro ⟨_,_,other,_,w,_,_,head',step⟩
    obtain ⟨rfl,rfl⟩ := atG.unique other
    cases head.symm.trans head'
    exact step
  · exact fun step => ⟨c,s,atG,valid,v,cap,q,head,step⟩

theorem empty (atG : At h g c s) (valid : s.state = .drainingQueue)
    (clear : s.queue = []) :
    Flow δ r g h .drain f out ↔ f = store h g c {s with state := .completed} ∧ out = .ok () := by
  constructor
  · intro steps
    cases steps with
    | pause one =>
      rw [transfer_at atG valid,draining,clear] at one
      exact ⟨by simpa only [clear] using one.1,rfl⟩
    | fail one | advance one _ =>
      rw [transfer_at atG valid,draining,clear] at one
      cases one.2
  · rintro ⟨rfl,rfl⟩
    apply Flow.pause
    rw [transfer_at atG valid,draining,clear]
    exact ⟨rfl,rfl⟩

theorem return_head (atG : At h g c s) (valid : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,v,cap⟩ :: q) :
    Flow δ r g h .drain f out ↔ Flow δ r g h .awaitReturn f out := by
  constructor
  · intro steps
    cases steps with
    | pause one | fail one =>
      rw [transfer_at atG valid,draining,head] at one
      cases one.2
    | advance one tail =>
      rw [transfer_at atG valid,draining,head] at one
      obtain ⟨rfl,eq⟩ := one
      cases eq
      exact tail
  · intro tail
    refine .advance ?_ tail
    rw [transfer_at atG valid,draining,head]
    exact ⟨rfl,rfl⟩

/-- A successful drain stops at exactly one of the two control exits.
Subscription and empty-queue completion cannot be interchanged. -/
def Exit (δ : Dispatch) (r : Realm) (g : ObjectId) (f : Heap) : Prop :=
  (∃ h c s, At h g c s ∧ s.state = .drainingQueue ∧ s.queue = [] ∧
    f = store h g c {s with state := .completed}) ∨
  (∃ h c s v cap q resolved promise,
    At h g c s ∧ s.state = .drainingQueue ∧ s.queue = ⟨.returnValue,v,cap⟩ :: q ∧
    PromiseAudit.promise δ r r.promiseConstructor v h resolved (.ok promise) ∧
    subscribe δ r g promise resolved f (.ok (.inr ())))

theorem exit_step (step : transfer δ r g phase h f (.ok (.inr ()))) : Exit δ r g f := by
  obtain ⟨c,s,atG,valid,next⟩ := step
  cases phase with
  | drain =>
    change draining δ r h g c s f _ at next
    unfold draining at next
    rcases eq : s.queue with _|⟨⟨(_|_|_),v,cap⟩,qs⟩ <;> rw [eq] at next
    · exact .inl ⟨h,c,s,atG,valid,eq,by simpa only [eq] using next.1⟩
    all_goals simp [followed,success] at next
  | awaitReturn =>
    obtain ⟨v,cap,q,head,m,report,resolve,tail⟩ := next
    cases report with
    | ok promise => exact .inr ⟨_,_,_,_,_,_,_,_,atG,valid,head,resolve,tail⟩
    | error e => simp [followed,success] at tail

theorem Flow.exit (flow : Flow δ r g h phase f (.ok ())) : Exit δ r g f := by
  generalize eq : (Except.ok () : Outcome Unit) = result at flow
  induction flow with
  | pause step => exact exit_step step
  | fail _ => cases eq
  | advance _ _ ih => exact ih eq

end Ecma262.Runtime.AsyncGeneratorAudit

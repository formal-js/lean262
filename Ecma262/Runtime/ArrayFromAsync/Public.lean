module

public import Ecma262.Runtime.ArrayFromAsync.ArrayLike
public import Ecma262.Runtime.AsyncFunctionAuditSuspension

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open ArrayFrom (Installed Link publicCall)
open AsyncFunctionAudit (save Exit callback block_iff)
open WeakConstructors (enter)
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r caller : Realm} {h m f z : Heap} {fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {ctor : Value} {cap : PromiseCapability} {ctx frame : ExecutionContext}
  {i : Nat} {mode : Mode} {resume : Outcome Value → Program Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

def job (r : Realm) (ctor : Value) (args : List Value) :=
  Program.bind (prepare r ctor (argument args 0) (argument args 1))
    (process r (argument args 1) (argument args 2))

def begin (δ : Dispatch) (body : Statement) (ctx : ExecutionContext)
    (cap : PromiseCapability) (h f : Heap) : Prop :=
  (∃ mid result reject v ignored, Exit result reject v ∧
    Runs δ {h with contexts := ctx :: h.contexts} body mid (.ok result) ∧
    Runs δ {mid with contexts := h.contexts}
      (invoke (callback cap reject) (.call .undefined [v])) f (.ok ignored)) ∨
  (∃ mid i frame resume,
    Suspends δ {h with contexts := ctx :: h.contexts} body mid (.awaitAt i) resume ∧
    mid.contexts = frame :: h.contexts ∧ mid.suspensions i = none ∧
    f = save h mid i ⟨frame,cap,resume⟩)

/-- Capability allocation is outside the async body. Abrupt operations
*inside* it are converted into completion records and sent to reject,
not thrown synchronously by the public method. -/
def launch (δ : Dispatch) (r : Realm) (p : Program Value) : Effect Value := fun h f out =>
  (∃ mid cap ctx, Runs δ h (newIntrinsicCapability r) mid (.ok cap) ∧
    mid.contexts.head? = some ctx ∧ begin δ (task r p) ctx cap mid f ∧ out = .ok (.object cap.promise)) ∨
  (∃ err, Runs δ h (newIntrinsicCapability r) f (.error err) ∧ out = .error err)

theorem run_launch (p : Program Value) :
    run δ (asyncBuiltin r p) = launch δ r p := by
  funext h f out
  apply propext
  change Runs δ h (Program.bind (newIntrinsicCapability r) (fun cap =>
    Program.bind (asyncFunctionStart cap (task r p))
      (fun _ => .done (.object cap.promise)))) f out ↔ _
  rw [Conventions.question_iff,launch]
  apply or_congr_left
  constructor
  · rintro ⟨mid,cap,made,rest⟩
    simp only [asyncFunctionStart,Bind.bind,Program.bind_assoc] at rest
    obtain ⟨_,_,read,tail⟩ := Conventions.steps_iff.mp rest
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.issued read
    dsimp only [Conventions.continueWith] at tail
    obtain ⟨ctx,active,post⟩ := EnvironmentRecords.required_iff.mp tail
    cases post with
    | startAsync started tail =>
      cases tail
      exact ⟨_,cap,ctx,made,active,block_iff.mp started,rfl⟩
  · rintro ⟨mid,cap,ctx,made,active,started,rfl⟩
    refine ⟨mid,cap,made,.step .contexts ?_⟩
    simp only [Program.bind,Bind.bind,active]
    exact .step .resolve (.startAsync (block_iff.mpr started) .done)

theorem observed (ins : Installed r h) (link : Link r h .fromAsync fn) :
    Runs dispatch h (publicCall r (lit "fromAsync") ctor args) f out ↔
      ArrayPublic.observe r fn (launch dispatch r (job r ctor args)) h f out := by
  apply ArrayFrom.observed ins link
  change run _ (asyncBuiltin _ (arrayFromAsync _ _ _ _ _)) = _
  rw [code,run_launch]; rfl

theorem installed (ins : Installed r h) :
    ∃ fn, Link r h .fromAsync fn ∧
      ∀ ctor args f out, Runs dispatch h (publicCall r (lit "fromAsync") ctor args) f out ↔
        ArrayPublic.observe r fn (launch dispatch r (job r ctor args)) h f out := by
  obtain ⟨id,link⟩ := ins.methods .fromAsync
  exact ⟨id,link,fun _ _ _ _ => observed ins link⟩

/-- The installed method returns its own promise at the first Await.
The copied frame, continuation and capability are stored together and
the caller's contexts are restored. -/
theorem parked (ins : Installed r h) (link : Link r h .fromAsync fn)
    (made : Runs dispatch (enter h r fn) (newIntrinsicCapability r) m (.ok cap))
    (active : m.contexts.head? = some ctx)
    (chosen : setup dispatch r ctor (argument args 0) (argument args 1)
      {m with contexts := ctx :: m.contexts} z (.ok mode))
    (pause : Suspends dispatch z (process r (argument args 1) (argument args 2) mode)
      f (.awaitAt i) resume)
    (top : f.contexts = frame :: m.contexts) (fresh : f.suspensions i = none) :
    let continuation := fun ans => task r (resume ans)
    let last := save h f i ⟨frame,cap,continuation⟩
    Runs dispatch h (publicCall r (lit "fromAsync") ctor args) last (.ok (.object cap.promise)) ∧
    last.suspensions i = some ⟨frame,cap,continuation⟩ ∧ last.contexts = h.contexts ∧
    last.objects = f.objects ∧ last.promiseJobs = f.promiseJobs := by
  intro continuation last
  rw [←run_setup] at chosen
  refine ⟨(observed ins link).mpr ?_,ite_eq_left rfl,rfl,rfl,rfl⟩
  refine ⟨save m f i ⟨frame,cap,continuation⟩,.inl ⟨_,_,_,made,active,
    .inr ⟨f,i,frame,continuation,?_,top,fresh,rfl⟩,rfl⟩,rfl⟩
  exact pause_task (SimpleAudit.before chosen pause)

theorem reject_body (ins : Installed r h) (link : Link r h .fromAsync fn)
    (made : Runs dispatch (enter h r fn) (newIntrinsicCapability r) m (.ok cap))
    (active : m.contexts.head? = some ctx)
    (failure : Runs dispatch {m with contexts := ctx :: m.contexts} (job r ctor args) z (.error e))
    (thrown : Runs dispatch z (thrownValue r e) t (.ok v))
    (reject : Runs dispatch {t with contexts := m.contexts}
      (asyncSettlement cap (.throw v)) f (.ok ignored)) :
    Runs dispatch h (publicCall r (lit "fromAsync") ctor args)
      {f with contexts := h.contexts} (.ok (.object cap.promise)) := by
  refine (observed ins link).mpr ⟨f,.inl ⟨_,_,_,made,active,?_,rfl⟩,rfl⟩
  exact .inl ⟨_,_,_,_,_,.thrown v,task_error failure thrown,reject⟩

end Ecma262.Runtime.ArrayFromAsync

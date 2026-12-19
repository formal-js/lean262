module

public import Ecma262.Runtime.AtomicsAudit.Installation
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.HostLayer.Boundary
public import Ecma262.Runtime.CollectionAbruptBase

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

def program (r : Realm) (args : List Value) : Method → Program Value
  | .main a => atomicMethod r a args
  | .wait => atomicWait r args
  | .waitAsync => atomicWaitAsync r args
  | .notify => atomicNotify r args

def publicCall (r : Realm) (op : Method) (args : List Value) :=
  invokeValue r (.object r.atomicsObject) (.str (label op)) args

theorem Installed.public_iff (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op args) final out ↔
    Runs dispatch h (wrap r fn (program r args op)) final out := by
  obtain ⟨c,found,flavor,plain,_⟩ := installed.ordinary
  obtain ⟨desc,entry⟩ := link
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  have read : TemplateAudit.Exact dispatch h (get r.atomicsObject (.str (label op))) h (.object fn) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  change Runs _ _ (Program.bind (get r.atomicsObject (.str (label op)))
    (fun v => call v (.object r.atomicsObject) args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read,entry.call_iff]
  cases op <;> rfl

theorem Installed.success (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op args) final (.ok v) ↔
    ∃ stop, Runs dispatch (enter h r fn) (program r args op) stop (.ok v) ∧
      final = {stop with contexts := h.contexts} := by
  rw [installed.public_iff link,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,enter]

theorem Installed.abrupt (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op args) final (.error reason) ↔
    ∃ mid stop e, Runs dispatch (enter h r fn) (program r args op) mid (.error e) ∧
      CollectionAbrupt.Published r mid e stop reason ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.public_iff link,wrap,GlobalAudit.restored]
  simp only [CollectionAbrupt.expose_error,enter]
  constructor
  · rintro ⟨_,⟨_,_,a,b⟩,c⟩
    exact ⟨_,_,_,a,b,c⟩
  · rintro ⟨_,_,_,a,b,c⟩
    exact ⟨_,⟨_,_,a,b⟩,c⟩

theorem Installed.fault (installed : Installed r h) (space : h.objects err = none)
    (body : ∀ f, Runs dispatch (enter h r f) (program r args op)
      (enter h r f) (.error (.fault reason))) :
    Runs dispatch h (publicCall r op args) (h.set err (errorCell (r.errorProto (.native reason))))
      (.error (.thrown (.object err))) := by
  obtain ⟨f,link⟩ := installed.methods op
  exact (installed.public_iff link).mpr (withContext_restores _ _ _ _ _ _
    ((body f).expose_fault r space))

def event (δ : Dispatch) (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .pause, out => final = {h with spinSignals := h.spinSignals + δ.host.spinWaitSignal.toNat} ∧
      out = .ok ()
  | _, .agent, out => final = h ∧ out = .ok δ.host.agent
  | _, .agentCanSuspend, out => final = h ∧ out = .ok δ.host.agentCanSuspend
  | _, .agentSignifier, out => final = h ∧ out = .ok δ.host.agentSignifier
  | _, .waitPadding, out => final = {h with waitCount := h.waitCount + 1} ∧
      out = .ok (δ.host.waitPadding h.waitCount)
  | _, .resolve slot, out => final = h ∧ ∃ y, slot = some y ∧ out = .ok y
  | _, .enqueueWaitTimeout r key w delay, out => delay.isFinite = true ∧
      delay.lessThan .zero = some false ∧
      final = {h with waitTimeouts := h.waitTimeouts ++ [⟨r,key,w,delay⟩]} ∧ out = .ok ()
  | _, .waiter op, out => ∃ before after x emit,
      Memory.Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier op h.waiters before ∧
      Memory.Waiters.Step δ.host.agentSignifier h.memoryEvents.length δ.host.agentCanSuspend
        before op after x emit ∧
      final = {h with waiters := after, memoryEvents :=
        if emit then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents} ∧ out = .ok x
  | _, .resumeWait k w, out =>
      Executes δ h (.waiter (.resume k w none)) final out ∨
      ∃ h₁ now, Executes δ h .now h₁ (.ok now) ∧
        Executes δ h₁ (.waiter (.resume k w (some now.val))) final out
  | _, _, _ => True

theorem effect {α} {cmd : Command α} {out : Outcome α} (exec : Executes δ h cmd final out) :
    event δ h final cmd out := by
  cases exec <;> first | exact True.intro | exact ⟨rfl,rfl⟩ | skip
  case resolve => exact ⟨rfl,_,rfl,rfl⟩
  case enqueueWaitTimeout a b => exact ⟨a,b,rfl,rfl⟩
  case waiter interference step => exact ⟨_,_,_,_,interference,step,rfl,rfl⟩
  case resumeNotified step => exact .inl step
  case resumeTimeout time step => exact .inr ⟨_,_,time,step⟩

theorem Installed.pause (installed : Installed r h) :
    Runs dispatch h (publicCall r (.main .pause) args) final out ↔
      final = {h with spinSignals := h.spinSignals + host.spinWaitSignal.toNat} ∧
      out = .ok .undefined := by
  obtain ⟨f,link⟩ := installed.methods (.main .pause)
  constructor
  · intro run
    cases out with
    | ok v =>
      obtain ⟨_,raw,rfl⟩ := (installed.success link).mp run
      cases raw with | step cmd tail => obtain ⟨rfl,rfl⟩ := effect cmd; cases tail; exact ⟨rfl,rfl⟩
    | error err =>
      obtain ⟨_,_,_,raw,_⟩ := (installed.abrupt link).mp run
      cases raw with | step cmd tail => obtain ⟨rfl,rfl⟩ := effect cmd; cases tail
  · rintro ⟨rfl,rfl⟩
    exact (installed.success link).mpr ⟨_,.step .pause .done,rfl⟩

theorem Installed.lockFree (installed : Installed r h) (link : Link r h (.main .isLockFree) fn) :
    Runs dispatch h (publicCall r (.main .isLockFree) args) final (.ok v) ↔
      ∃ stop n, Runs dispatch (enter h r fn)
        (interpret (toIntegerOrInfinity r.options (argument args 0))) stop (.ok n) ∧
        final = {stop with contexts := h.contexts} ∧ v = .boolean (isLockFree host.agent n) := by
  rw [installed.success link]
  simp only [program,atomicMethod,Bind.bind]
  constructor
  · rintro ⟨_,raw,rfl⟩
    obtain ⟨_,_,coerce,next⟩ := normal raw
    cases next with | step cmd tail => obtain ⟨rfl,rfl⟩ := effect cmd; cases tail; exact ⟨_,_,coerce,rfl,rfl⟩
  · rintro ⟨_,_,coerce,rfl,rfl⟩
    exact ⟨_,coerce.bind_normal (.step .agent .done),rfl⟩

end Ecma262.Runtime.AtomicsAudit

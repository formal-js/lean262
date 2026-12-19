import Ecma262.Runtime.Tail.Resources.Effects
import Ecma262.Runtime.SymbolAudit.Installation

namespace Ecma262.Runtime.Tail.Resources.Effects.Tests
open WeakConstructors (active enter wrap)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {r owner initial : Realm} {job : PromiseJob}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {fn last id : ObjectId} {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

def post (h : Heap) (r : Realm) (job : PromiseJob) :=
  {h with promiseJobs := h.promiseJobs ++ [ScheduledPromiseJob.mk job (some r) (getActiveScriptOrModule h.contexts)]}

/-- A failing argument preparation is observable even on a noncallable
callee. The forwarding operation checks callability first instead. -/
example (δ : Dispatch) (r : Realm) (job : PromiseJob) (h : Heap) :
    let args : Arguments := do
      Program.issue (.enqueuePromise job (some r))
      .raise .rangeError
    Runs δ h (evaluateCall .undefined (.value .undefined) args true)
      (post h r job) (.error (.fault .rangeError)) ∧
    Runs δ h (Program.bind (forward .undefined .undefined args) resume)
      h (.error (.fault .typeError)) := by
  exact ⟨.step .enqueuePromise .done,.done⟩

/-- The request producer and dispatch stage enqueue separate jobs.
The job posted during dispatch still sees the source on the released caller. -/
def posts (r : Realm) (one two : PromiseJob) : Family Nat Nat (Option ScriptOrModule) where
  frame := fun _ => {realm := r}
  body
    | 0 => do return .inr (getActiveScriptOrModule (← Program.issue .contexts))
    | n+1 => do
      Program.issue (.enqueuePromise one (some r))
      return .inl n
  select := fun n => do
    Program.issue (.enqueuePromise two (some r))
    return n

variable {one two : PromiseJob}

theorem posts_compatible : (posts r one two).Compatible := by
  apply Family.compatible
  · rintro (_|n)
    · exact Stable.contexts (k := fun s => .done (Sum.inr (α := Nat) (getActiveScriptOrModule s)))
        (fun _ _ eq => congrArg (fun v => Program.done (Sum.inr (α := Nat) v)) eq.active) (fun _ => .done _)
    · exact Stable.bind (Stable.post one (some r)) (fun _ => .done _)
  · intro n
    exact Stable.bind (Stable.post two (some r)) (fun _ => .done _)

def history (r : Realm) (one two : PromiseJob) (src : Option ScriptOrModule) :
    Nat → List ScheduledPromiseJob
  | 0 => []
  | n+1 => ⟨one,some r,src⟩ :: ⟨two,some r,src⟩ :: history r one two src n

/-- Every job of either kind is enqueued exactly once per transfer,
in order and with the original inherited ScriptOrModule. -/
theorem posts_run (n : Nat) :
    let src := getActiveScriptOrModule h.contexts
    Runs δ h ((posts r one two).execute .bounded n)
      {h with promiseJobs := h.promiseJobs ++ history r one two src n} (.ok src) := by
  dsimp only
  induction n generalizing h with
  | zero =>
    rw [history,List.append_nil,Family.nested posts_compatible,Family.layer,GlobalAudit.restored]
    refine ⟨{h with contexts := {realm := r} :: h.contexts},?_,rfl⟩
    exact Conventions.question_iff.mpr (.inl ⟨_,_,Family.stage_stop.mpr
      (.step .contexts .done),.done⟩)
  | succ n ih =>
    let m := posts r one two
    let start := {h with contexts := m.frame (n+1) :: h.contexts}
    let next := post (released (post start r one)) r two
    have stage : Runs δ start (m.stage (n+1)) next (.ok (.inl n)) :=
      Family.stage_call.mpr ⟨post start r one,n,.step .enqueuePromise .done,
        .step .enqueuePromise .done⟩
    rw [Family.nested posts_compatible,Family.layer,GlobalAudit.restored]
    refine ⟨_,Conventions.question_iff.mpr (.inl ⟨_,_,stage,ih (h := next)⟩),?_⟩
    simp only [next,post,released,start,m,posts,releaseTop,history,List.append_assoc,
      List.cons_append,List.nil_append]
    rfl

/-- A cross-realm call into Symbol.prototype.valueOf with an invalid
receiver. The terminal method creates the sole TypeError in its own
realm, including for arbitrarily many intervening forwarding calls. -/
theorem cross_realm (ins : FunctionPrototype.Installed r h)
    (link : FunctionPrototype.Link r h .call fn)
    (target : SymbolAudit.At owner h .valueOf last)
    (fresh : h.objects id = none) (n : Nat) :
    let x := (Target.mk last .null []).through fn n
    Runs machine h (FunctionPrototype.publicCall r .call (.object x.fn) (x.recv :: x.args))
      (h.set id (errorCell (owner.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  let a : Route := ⟨fn,r,⟨last,.null,[]⟩,owner,.raise .typeError⟩
  obtain ⟨c,found,who,which,yes,_⟩ := target.2.live
  have diff : last ≠ fn := by
    intro eq
    obtain ⟨cell,live,_,tag,_⟩ := link.2.live
    rw [eq,live] at found
    cases found
    rw [which] at tag
    cases tag
  have ok : a.Ready opts h :=
    ⟨link.2,diff,c,.symbolValue,found,yes,who,which,rfl⟩
  have safe : Stable a.terminal := Stable.finish (.error (.fault .typeError))
  apply (Route.public_call (a := a) ins link diff ok.endpoint safe n).mpr
  apply (Route.terminal_iff ok safe (n+1)).mpr
  apply GlobalAudit.restored.mpr
  have boom : Runs machine (enter h owner last) a.terminal (enter h owner last)
      (.error (.fault .typeError)) := .done
  exact ⟨_,boom.expose_fault owner fresh,rfl⟩

end Ecma262.Runtime.Tail.Resources.Effects.Tests

module

public import Ecma262.Runtime.Tail.Resources.EffectsExpose
public import Ecma262.Runtime.JSONEvaluation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects
open WeakConstructors (active enter wrap)
open TemplateAudit (Exact)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Prepending a Function.prototype.call invocation changes the receiver
to the callee and the zeroth argument to the former receiver. -/
def Target.via (x : Target) (fn : ObjectId) : Target :=
  ⟨fn,.object x.fn,x.recv :: x.args⟩

def Target.through (x : Target) (fn : ObjectId) : Nat → Target
  | 0 => x
  | n+1 => (x.through fn n).via fn

/-- A forwarding fragment, parameterized by its last built-in's code.
Execution stops at exactly the specified target and argument vector. -/
structure Route where
  fn : ObjectId
  realm : Realm
  last : Target
  owner : Realm
  terminal : Program Value

namespace Route
variable {a : Route} {x : Target} {h f : Heap} {c : Cell} {δ : Dispatch}
  {out : Outcome Value}

def frame (a : Route) (x : Target) :=
  active (if x.fn = a.fn then a.realm else a.owner) x.fn

def body (a : Route) (x : Target) : Program (Request ⊕ Value) :=
  if x.fn = a.fn then forward x.recv (argument x.args 0) (.done x.args.tail)
  else if x.fn = a.last.fn ∧ x.recv = a.last.recv ∧ x.args = a.last.args then
    do return .inr (← exposeThrow a.owner a.terminal)
  else required none

def loop (a : Route) := calls a.frame a.body

theorem compatible (ok : Stable a.terminal) : a.loop.Compatible := by
  apply calls_compatible
  intro x
  unfold body
  split
  · exact stable_forward _ _ (.done _)
  split
  · exact Stable.bind (ok.expose a.owner) (fun _ => .done _)
  · exact Stable.assertion none

theorem end_layer (diff : a.last.fn ≠ a.fn) (next : Target → Program Value) :
    a.loop.layer a.last next = wrap a.owner a.last.fn a.terminal := by
  simp only [Family.layer,Family.stage,loop,calls,body,frame,diff,ite_false,and_self,
    ite_true,Bind.bind,Program.bind_assoc]
  apply congrArg (withContext _)
  exact JSON.LiteralEvaluation.bind_done _

theorem forward_layer (a : Route) (x : Target) :
    a.loop.layer (x.via a.fn) Target.invoke =
      withContext (active a.realm a.fn) (functionCall (.object x.fn) x.recv x.args) := by
  rw [loop,layer_eq,functionCall_eq]
  simp only [body,frame,Target.via,ite_true]
  rfl

/-- Every real forwarding activation reads the target twice, once
before release in Function.prototype.call and once in Call. -/
theorem transfer (a : Route) (x : Target)
    (found : h.objects x.fn = some c) (callable : c.callable = true) :
    Exact δ (enter h a.realm a.fn) (a.loop.stage (x.via a.fn))
      (enter h a.realm a.fn) (.inl x) := by
  intro final result
  have live : (enter h a.realm a.fn).objects x.fn = some c := found
  have first : Exact δ (enter h a.realm a.fn) (isCallable (.object x.fn))
      (enter h a.realm a.fn) true := by
    intro f res
    simp only [isCallable,Bind.bind,CollectionKeys.Methods.read_at live,callable]
    exact ArrayInstances.done_iff
  have second : Exact δ (enter h a.realm a.fn)
      (Request.select ⟨.object x.fn,x.recv,x.args⟩) (enter h a.realm a.fn) x := by
    intro f res
    simp only [Request.select,Bind.bind,CollectionKeys.Methods.read_at live,callable,ite_true]
    exact ArrayInstances.done_iff
  have release : Exact δ (enter h a.realm a.fn) prepareForTailCall (enter h a.realm a.fn) () :=
    fun _ _ => release_iff
  simp only [Family.stage,loop,calls,body,Target.via,ite_true,forward,Bind.bind,
    Program.bind_assoc,ProxyAudit.exact_bind first]
  change Runs δ _ (Program.bind prepareForTailCall (fun _ =>
    Program.bind (Request.select ⟨.object x.fn,x.recv,x.args⟩)
      (fun y => Program.done (Sum.inl y)))) _ _ ↔ _
  rw [ProxyAudit.exact_bind release,ProxyAudit.exact_bind second]
  exact ArrayInstances.done_iff

theorem forwarding (a : Route) (x : Target)
    (found : h.objects x.fn = some c) (callable : c.callable = true)
    (next : Target → Program Value) :
    Runs δ h (a.loop.layer (x.via a.fn) next) f out ↔
    Runs δ h (withContext (active a.realm a.fn) (next x)) f out := by
  rw [Family.layer,GlobalAudit.restored,GlobalAudit.restored]
  apply exists_congr
  intro mid
  apply and_congr_left
  intro _
  have eq : a.loop.frame (x.via a.fn) = active a.realm a.fn := by
    simp only [loop,calls,frame,Target.via,ite_true]
  rw [eq]
  have proof := transfer (δ := δ) a x found callable
  unfold enter at proof
  rw [ProxyAudit.exact_bind proof]

end Route
end Ecma262.Runtime.Tail.Resources.Effects

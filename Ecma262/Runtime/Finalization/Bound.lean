module

public import Ecma262.Runtime.Finalization.Job
public import Ecma262.Runtime.WeakConstructors

@[expose] public section

namespace Ecma262.Runtime.Finalization.Reentry
open WeakConstructors
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {g fn o other : ObjectId}
    {c : Cell} {v recv : Value} {args before : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def bound (r : Realm) (target : ObjectId) (recv : Value) (before : List Value) : Cell :=
  {base := Ordinary.create (some r.functionProto),callable := true,
    flavor := .bound target recv before}

theorem through_bound (found : h.objects g = some (bound r fn recv before))
    (run : Runs dispatch h (call (.object fn) recv (before ++ args)) f out) (ignored : Value) :
    Runs dispatch h (call (.object g) ignored args) f out := by
  exact .step (.read found) (.step (.invoke found rfl run) .done)

/-- The call method releases its activation resources before dispatching
its receiver. Its return restores the original caller stack. -/
theorem through_call (entry : Entry r h fn .functionCall (lit "call") 1 false)
    (seen : h.objects g = some c) (enabled : c.callable = true)
    (run : Runs dispatch (enter h r fn) (call (.object g) recv args) f (.ok v)) :
    Runs dispatch h (call (.object fn) (.object g) (recv :: args))
      {f with contexts := h.contexts} (.ok v) := by
  apply entry.call_iff.mpr
  apply withContext_restores _ _ f _ _ _
  apply Runs.expose_normal
  change Runs _ (enter h r fn) (functionCall (.object g) recv args) _ _
  refine .step (.read seen) ?_
  simp only [Program.bind,enabled]
  exact .step .contexts (.step .replaceContexts run)

/-- Function.prototype.call.bind(Function.prototype.call) invokes
the held value with undefined receiver and no arguments. The held
function may be created after the registry itself. -/
theorem invoke_held (entry : Entry r h fn .functionCall (lit "call") 1 false)
    (boundCall : h.objects other = some (bound r fn (.object fn) []))
    (seen : h.objects g = some c) (enabled : c.callable = true)
    (run : Runs dispatch (enter (enter h r fn) r fn) (call (.object g) .undefined []) f (.ok v)) :
    Runs dispatch h (hostCallJobCallback false {callback := other} .undefined [.object g])
      {f with contexts := h.contexts} (.ok v) := by
  obtain ⟨_,atFn,_,_,callable,_⟩ := entry.live
  apply through_bound (args := [.object g]) boundCall _ .undefined
  change Runs _ _ (call (.object fn) (.object fn) [.object g]) _ _
  let first := enter h r fn
  apply through_call (args := []) (f := {f with contexts := first.contexts}) entry atFn callable
  apply (entry.after (final := first) rfl).call_iff.mpr
  apply withContext_restores _ _ f _ _ _
  apply Runs.expose_normal
  change Runs _ (enter first r fn) (functionCall (.object g) .undefined []) _ _
  refine .step (.read seen) ?_
  simp only [Program.bind,enabled]
  exact .step .contexts (.step .replaceContexts run)

end Ecma262.Runtime.Finalization.Reentry

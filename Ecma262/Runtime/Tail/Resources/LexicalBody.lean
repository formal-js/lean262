module

public import Ecma262.Runtime.Tail.Resources.Effects
public import Ecma262.Runtime.CallableAuditDelete
public import Ecma262.Runtime.CallAudit.Core

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open CallableAudit (Concise code afterSetup finish)
open Effects (Request released release_iff)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def self : Evaluation := do return .value (← resolveThisBinding)

/-- The two cases are the compiler's own concise arrow bodies. In the
call case the last Boolean argument of CallAudit.evaluate enables the
tail-position Call. Both bodies inherit strict mode. -/
def statement (r : Realm) (tail : Bool) : Statement :=
  returnStatement r (some (if tail then
    CallAudit.evaluate r true true self (argumentListEvaluation r []) else self))

/-- A certificate for a specialization at one function identity.
The code includes no parameters and no preceding statements. -/
structure Arrow (opts : ScriptSyntax.Options) where
  home : Realm
  slots : FunctionSlots
  tail : Bool
  shape : Concise slots
  compiled : compileFunction home slots opts = .ok (code (statement home tail))

abbrev Table (opts : ScriptSyntax.Options) := ObjectId → Option (Arrow opts)

variable {δ : Dispatch} {h f : Heap} {v : ObjectId} {c : Cell} {out : Outcome Value}

theorem finish_return (r : Realm) :
    finish (statement r false) = resolveThisBinding := by
  simp only [statement,finish,returnStatement,evalValue,self,Bool.false_eq_true,ite_false,
    Bind.bind,Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

theorem finish_call (r : Realm) :
    finish (statement r true) =
      Program.bind resolveThisBinding (fun value =>
        evaluateCall value (.value value) (.done []) true) := by
  simp only [statement,finish,returnStatement,evalValue,self,ite_true,CallAudit.evaluate,
    Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind resolveThisBinding)
  funext value
  change Program.bind
    (Program.bind (evaluateCall value (.value value) (.done []) true) (fun v => .done (Operand.value v)))
    _ = _
  rw [Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

def target (x : ObjectId) := Runtime.invoke x (.call .undefined [])

/-- ResolveThisBinding searches a lexical chain. The callee operand
is a value, so there is no direct eval branch or implicit receiver. -/
theorem call (r : Realm) (lookup : Exact δ h resolveThisBinding h (.object v))
    (live : h.objects v = some c) (yes : c.callable = true) :
    Runs δ h (finish (statement r true)) f out ↔ Runs δ (released h) (target v) f out := by
  rw [finish_call,ProxyAudit.exact_bind lookup]
  have test : Exact δ h (isCallable (.object v)) h true := by
    intro endHeap result
    simp only [isCallable,Bind.bind,CollectionKeys.Methods.read_at live,yes]
    exact ArrayInstances.done_iff
  have stage : Exact δ h prepareForTailCall (released h) () := fun _ _ => release_iff
  change Runs δ h (Program.bind (isCallable (.object v)) (fun ok =>
      if ok then Program.bind prepareForTailCall (fun _ => Runtime.call (.object v) .undefined [])
      else .raise .typeError)) f out ↔ _
  have saved : (released h).objects v = some c := live
  rw [ProxyAudit.exact_bind test,ite_eq_left rfl,ProxyAudit.exact_bind stage]
  simp only [Runtime.call,Bind.bind,CollectionKeys.Methods.read_at saved,yes,ite_true]
  rfl

/-- The compact form uses the same lookup, callability check, release
and second callability check. It returns the selected identity to the
repeatFrom continuation in place of making a nested invocation. -/
def exit (tail : Bool) : Program (ObjectId ⊕ Value) := do
  let x ← resolveThisBinding
  unless tail do return .inr x
  unless ← isCallable x do return ← .raise .typeError
  prepareForTailCall
  return .inl (← Request.select ⟨x,.undefined,[]⟩).fn

theorem exit_call (lookup : Exact δ h resolveThisBinding h (.object v))
    (live : h.objects v = some c) (yes : c.callable = true) :
    Exact δ h (exit true) (released h) (.inl v) := by
  intro last result
  have saved : (released h).objects v = some c := live
  have stage : Exact δ h prepareForTailCall (released h) () := fun _ _ => release_iff
  have test : Exact δ h (isCallable (.object v)) h true := by
    intro endHeap res
    simp only [isCallable,Bind.bind,CollectionKeys.Methods.read_at live,yes]
    exact ArrayInstances.done_iff
  have confirm : Exact δ (released h) (Request.select ⟨.object v,.undefined,[]⟩)
      (released h) ⟨v,.undefined,[]⟩ := by
    intro endHeap res
    simp only [Request.select,Bind.bind,CollectionKeys.Methods.read_at saved,yes,ite_true]
    exact ArrayInstances.done_iff
  simp only [exit,Bind.bind,ProxyAudit.exact_bind lookup,ite_true,ProxyAudit.exact_bind test,
    ProxyAudit.exact_bind stage,ProxyAudit.exact_bind confirm]
  exact ArrayInstances.done_iff

theorem exit_return (lookup : Exact δ h resolveThisBinding h (.object v)) :
    Exact δ h (exit false) h (.inr (.object v)) := by
  intro last result
  simp only [exit,Bind.bind,ProxyAudit.exact_bind lookup,Bool.false_eq_true,ite_false]
  exact ArrayInstances.done_iff

end Ecma262.Runtime.Tail.Resources.Lexical

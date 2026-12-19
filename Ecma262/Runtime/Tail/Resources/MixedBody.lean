module

public import Ecma262.Runtime.Tail.Resources.MixedCapture
public import Ecma262.Runtime.Tail.Resources.MixedSetup
public import Ecma262.Runtime.StatementAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open ArrowAudit (installed closure)
open Lexical (Arrow atStack short target Fresh)
open Effects (released)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn arrow it : ObjectId} {id : EnvId}
  {a : Arrow opts} {recv : Value} {out : Outcome Value} {s : FunctionSlots}
  {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax}
local notation "machine" => ecmaDispatch initial opts host policy

structure ReturnsThis (opts : ScriptSyntax.Options) (t : OrdinaryFunctionSyntax) : Prop where
  shape : ∀ h ctx id, CallableAudit.Concise (closure h ctx id t)
  compiled : ∀ h ctx id, compileFunction ctx.realm (closure h ctx id t) opts =
    .ok (CallableAudit.code (Lexical.statement ctx.realm false))

def ReturnsThis.closureAt (p : ReturnsThis opts t) (h : Heap) (ctx : ExecutionContext)
    (id : EnvId) : Arrow opts :=
  ⟨ctx.realm,closure h ctx id t,false,p.shape h ctx id,p.compiled h ctx id⟩

def expression (r : Realm) (t : OrdinaryFunctionSyntax) : Evaluation :=
  CallAudit.evaluate r true true ((ScriptSyntax.arrowExpression t).eval r) (argumentListEvaluation r [])

def body (r : Realm) (t : OrdinaryFunctionSyntax) : BodyCode :=
  {run := sequence [returnStatement r (some (expression r t))]}

theorem eval (r : Realm) (t : OrdinaryFunctionSyntax) :
    evalValue r (expression r t) =
      Program.bind (instantiateArrowFunctionExpression t none) (fun value =>
        evaluateCall value (.value value) (.done []) true) := by
  simp only [expression,ScriptSyntax.arrowExpression,IR.Expr.eval,IR.Code.denote,evalValue,
    CallAudit.evaluate,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind (instantiateArrowFunctionExpression t none))
  funext value
  change Program.bind
    (Program.bind (evaluateCall value (.value value) (.done []) true) (fun v => .done (Operand.value v)))
    _ = _
  rw [Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

def created (h : Heap) (ctx : ExecutionContext) (id : EnvId) (t : OrdinaryFunctionSyntax)
    (arrow : ObjectId) := installed h ctx id t arrow JSString.empty

theorem tail (h : Heap) (ctx : ExecutionContext) (id : EnvId) (t : OrdinaryFunctionSyntax)
    (arrow : ObjectId) :
    let m := created h ctx id t arrow
    Runs δ m (evaluateCall (.object arrow) (.value (.object arrow)) (.done []) true) f out ↔
      Runs δ (released m) (target arrow) f out := by
  intro m
  have live : m.objects arrow = some (ArrowAudit.cell h ctx id t JSString.empty) := Heap.get_set ..
  have test : Exact δ m (isCallable (.object arrow)) m true := by
    intro last res
    simp only [isCallable,Bind.bind,CollectionKeys.Methods.read_at live]
    exact ArrayInstances.done_iff
  have stage : Exact δ m prepareForTailCall (released m) () := fun _ _ => Effects.release_iff
  change Runs δ m (Program.bind (isCallable (.object arrow)) (fun ok =>
      if ok then Program.bind prepareForTailCall (fun _ => Runtime.call (.object arrow) .undefined [])
      else .raise .typeError)) f out ↔ _
  have saved : (released m).objects arrow = some (ArrowAudit.cell h ctx id t JSString.empty) := live
  rw [ProxyAudit.exact_bind test,ite_eq_left rfl,ProxyAudit.exact_bind stage]
  simp only [Runtime.call,Bind.bind,CollectionKeys.Methods.read_at saved]
  rfl

theorem expression_iff (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some id) :
    Runs machine h (evalValue r (expression r t)) f out ↔
      ∃ fn, h.objects fn = none ∧ Runs machine (released (created h ctx id t fn))
        (target fn) f out := by
  rw [eval,Conventions.steps_iff]
  constructor
  · rintro ⟨m,res,alloc,call⟩
    obtain ⟨fn,⟨c,i,name,present,env,free,text,rfl⟩,rfl⟩ :=
      (ArrowAudit.instantiate t none).mp alloc
    rw [top] at present
    cases present
    rw [lex] at env
    cases env
    have empty : name = JSString.empty := Subtype.ext text
    subst name
    exact ⟨fn,free,(tail ..).mp call⟩
  · rintro ⟨fn,free,call⟩
    exact ⟨_,_,(ArrowAudit.instantiate t none).mpr ⟨fn,⟨ctx,id,JSString.empty,top,lex,
      free,rfl,rfl⟩,rfl⟩,(tail ..).mpr call⟩

theorem capture (p : ReturnsThis opts t) (env : h.envs id = some (.function e))
    (value : e.thisBinding = .initialized recv) :
    Captured (released (created h ctx id t arrow)) arrow (p.closureAt h ctx id) recv :=
  ⟨⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,rfl,⟨e,env,value⟩⟩

/-- Both calls have passed the same observable operations up to the tail
transfer. Every finite execution and every choice of fresh identities is
preserved when the arrow is dispatched on the shortened context list. -/
theorem expression_compact (p : ReturnsThis opts t) (top : h.contexts.head? = some ctx)
    (lex : ctx.lexical = some id) (env : h.envs id = some (.function e))
    (value : e.thisBinding = .initialized recv) :
    Runs machine h (evalValue r (expression r t)) f out ↔
      ∃ fn, h.objects fn = none ∧ Runs machine (released (created h ctx id t fn))
        (compact fn) f out := by
  rw [expression_iff top lex]
  exact exists_congr fun fn => and_congr_right fun _ => (capture p env value).equivalent

end Ecma262.Runtime.Tail.Resources.Mixed

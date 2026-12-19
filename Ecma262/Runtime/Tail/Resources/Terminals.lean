module

public import Ecma262.Runtime.Tail.Resources.TerminalsEvaluation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked)
open Mixed (destination)
open ArrowAudit (closure)
open InvariantAudit.Callable (context)
open CallableAudit (finish code)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {h : Heap} {fn : ObjectId} {s : FunctionSlots} {id : EnvId} {ctx : ExecutionContext}
  {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {b : Statement} {t : OrdinaryFunctionSyntax}
local notation "machine" => ecmaDispatch initial opts host policy

def tail (r : Realm) (t : OrdinaryFunctionSyntax) : Statement :=
  returnStatement r (some (Mixed.expression r t))

theorem finish_tail (r : Realm) (t : OrdinaryFunctionSyntax) :
    finish (tail r t) = evalValue r (Mixed.expression r t) := by
  simp only [tail,finish,returnStatement,Bind.bind,Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

/-- Evidence about the syntax of a chain of freshly created, immediately
invoked arrows. Each recursive case requires the actual compiler to
produce the next body for every capture environment. The leaf rule can
also be discharged for operations other than ResolveThisBinding. -/
inductive Plan (opts : ScriptSyntax.Options) : Statement → Prop
  | leaf (stmt : Statement) (ok : ∀ δ h, Preserves δ h (finish stmt)) : Plan opts stmt
  | call (r : Realm) (t : OrdinaryFunctionSyntax) (inner : Realm → Statement)
      (shape : ∀ h ctx id, CallableAudit.Concise (closure h ctx id t))
      (compiled : ∀ h ctx id, compileFunction ctx.realm (closure h ctx id t) opts =
        .ok (code (inner ctx.realm)))
      (rest : ∀ home, Plan opts (inner home)) : Plan opts (tail r t)

theorem Plan.receiver (r : Realm) : Plan opts (Lexical.statement r false) := by
  apply Plan.leaf
  intro δ h
  rw [Lexical.finish_return]
  exact current_this

theorem Plan.capture (p : Mixed.ReturnsThis opts t) : Plan opts (tail r t) :=
  .call r t (fun home => Lexical.statement home false) p.shape p.compiled Plan.receiver

theorem Plan.sufficient (plan : Plan opts b)
    (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some id) :
    Preserves machine h (finish b) := by
  induction plan generalizing h ctx id with
  | leaf _ ok => exact ok _ _
  | call home t inner shape compiled _ ih =>
    rw [finish_tail]
    apply nested top lex
    intro fn _
    have link : Linked (destination h ctx id t fn) opts fn ctx.realm (closure h ctx id t)
        (code (inner ctx.realm)) :=
      ⟨⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,compiled h ctx id⟩
    apply link.protects (shape h ctx id)
    intro xs env it _ _ _
    exact ih ctx.realm (ctx := context ctx.realm fn (closure h ctx id t) env) (id := env) rfl rfl

theorem Linked.arrow (link : Linked h opts fn r s (code b)) (shape : CallableAudit.Concise s)
    (plan : Plan opts b) (args : List Value) : Callee machine h ⟨fn,recv,args⟩ := by
  apply link.protects shape
  intro xs id it _ _ _
  exact plan.sufficient (ctx := context r fn s id) (id := id) rfl rfl

/-- Ordinary entry binds the supplied receiver and installs its own
arguments object. The live outer record survives all the nested tail
calls, including for the purpose of DisposeResources on exit. -/
theorem Linked.ordinary (link : Linked h opts fn r s ⟨[],Mixed.body r t⟩)
    (shape : Mixed.Strict s) (plan : Plan opts (tail r t)) :
    Terminal machine h ⟨fn,recv,[]⟩ := by
  apply link.strict shape rfl rfl rfl
  intro xs id obj it _ _ _ _
  let frame := Mixed.ready (stacked h xs) r fn s id recv obj it
  have site := Mixed.prepared (stacked h xs) r fn s id recv obj it
  have ok : Preserves machine frame (finish (tail r t)) :=
    plan.sufficient site.top site.lex
  rw [finish_tail] at ok
  have stmt : Preserves machine frame (Mixed.body r t).run := by
    change Preserves _ _ (sequence [returnStatement r (some (Mixed.expression r t))])
    rw [StatementAudit.one]
    exact ok.returned
  apply statement_list site.top site.lex (stmt.handle r).shift
  intro m v run
  obtain ⟨e,found,_,empty⟩ := site.outer
  exact ⟨e,(stmt.handle r).records run found,empty⟩

end Ecma262.Runtime.Tail.Resources.Terminals

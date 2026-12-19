module

public import Ecma262.Runtime.Tail.Resources.TerminalsDispatch

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked)
open InvariantAudit.Callable (context)
open Mixed (entry boundHeap ready populate Strict)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {h f : Heap} {s : FunctionSlots} {id : EnvId} {fn : ObjectId}
  {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {body : BodyCode} {δ : Dispatch}
local notation "machine" => ecmaDispatch initial opts host policy

theorem same_head {ctx : ExecutionContext} {xs ys : ContextStack}
    (same : Agreement (ctx :: xs) ys) : ∃ rest, ys = ctx :: rest := by
  have top := same.top
  cases ys with
  | nil => contradiction
  | cons c ys =>
    have eq : ctx = c := Option.some.inj top
    exact ⟨ys,by rw [eq]⟩

theorem binds (shape : Strict s) :
    Flex δ (entry h r fn s id) (ordinaryCallBindThis (context r fn s id) s.thisMode recv) := by
  intro ys f out eq run
  obtain ⟨rest,rfl⟩ := same_head (ctx := context r fn s id) (xs := h.contexts) eq
  obtain ⟨rfl,rfl⟩ := (Mixed.binds shape _ _).mp run
  exact ⟨_,eq,(Mixed.binds (h := stacked h rest) shape _ _).mpr ⟨rfl,rfl⟩⟩

theorem setup : Flex machine (boundHeap h r fn s id recv) (populate r) := by
  intro ys f out eq run
  obtain ⟨rest,rfl⟩ := same_head (ctx := context r fn s id) (xs := h.contexts) eq
  obtain ⟨obj,it,free,vacant,unused,rfl,rfl⟩ := Mixed.populate_iff.mp run
  exact ⟨_,eq,(Mixed.populate_iff (h := stacked h rest)).mpr
    ⟨obj,it,free,vacant,unused,rfl,rfl⟩⟩

/-- Strict ordinary calls of the empty parameter list with no actual
arguments and no declarations in the statement list. The unmapped
arguments object, iterator, fresh function environment, lexical
environment update, receiver binding and exception boundary are covered.
The residual premise concerns evaluation of the statement list only. -/
theorem Linked.strict (link : Linked h opts fn r s ⟨[],body⟩) (shape : Strict s)
    (vars : body.variables = []) (lex : body.lexical = []) (legacy : body.legacySites = [])
    (safe : ∀ xs id obj it, h.envs id = none → h.objects obj = none →
      (Mixed.withArgs h r obj).objects it = none → h.generators it = none →
      Flex machine (ready (stacked h xs) r fn s id recv obj it)
        (evaluateFunctionStatementList r body)) :
    Terminal machine h ⟨fn,recv,[]⟩ := by
  apply link.terminal
  intro xs id fresh
  have same : CallableAudit.frame (stacked h xs) r fn s id =
      entry (stacked h xs) r fn s id := by
    simp only [CallableAudit.frame,InvariantAudit.Callable.push,entry,Mixed.raw,shape.mode]
    rfl
  have code : evaluateFunctionBody r fn s ⟨[],body⟩ [] =
      Program.bind (populate r) fun _ =>
        CallableAudit.finish (evaluateFunctionStatementList r body) := by
    rw [← Mixed.fdi (r := r) (fn := fn) shape body vars lex legacy]
    simp only [evaluateFunctionBody,shape.field,shape.goal,shape.sync]
    rfl
  rw [same]
  simp only [inside,shape.ordinary,Bool.false_eq_true,ite_false,code,Bind.bind]
  apply (binds shape).bind
  intro m b set
  obtain ⟨rfl,_⟩ := (Mixed.binds shape _ _).mp set
  apply setup.bind
  intro u v go
  obtain ⟨obj,it,unused,vacant,clear,rfl,_⟩ := Mixed.populate_iff.mp go
  exact (safe xs id obj it fresh unused vacant clear).finish

end Ecma262.Runtime.Tail.Resources.Terminals

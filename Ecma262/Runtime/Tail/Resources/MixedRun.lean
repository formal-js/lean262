module

public import Ecma262.Runtime.Tail.Resources.MixedBody

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open Lexical (Arrow atStack short target Fresh)
open Effects (released)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn arrow obj it : ObjectId} {id : EnvId}
  {a : Arrow opts} {recv : Value} {out : Outcome Value} {s : FunctionSlots}
  {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax} {c : Cell}
local notation "machine" => ecmaDispatch initial opts host policy

structure CallSite (h : Heap) (ctx : ExecutionContext) (id : EnvId) (recv : Value) : Prop where
  top : h.contexts.head? = some ctx
  lex : ctx.lexical = some id
  outer : ∃ e, h.envs id = some (.function e) ∧ e.thisBinding = .initialized recv ∧
    e.resources = []

def destination (h : Heap) (ctx : ExecutionContext) (id : EnvId) (t : OrdinaryFunctionSyntax)
    (arrow : ObjectId) := released (created h ctx id t arrow)

def result (p : ReturnsThis opts t) (h : Heap) (ctx : ExecutionContext) (id : EnvId)
    (arrow : ObjectId) (inner : EnvId) (it : ObjectId) :=
  let m := destination h ctx id t arrow
  atStack ((p.closureAt h ctx id).ready m arrow inner it) m.contexts

def Transfer (p : ReturnsThis opts t) (h : Heap) (ctx : ExecutionContext) (id : EnvId)
    (f : Heap) :=
  ∃ arrow inner it, h.objects arrow = none ∧ Fresh (destination h ctx id t arrow) inner it ∧
    f = result p h ctx id arrow inner it

theorem CallSite.values (site : CallSite h ctx id recv) (p : ReturnsThis opts t) :
    Runs machine h (evalValue r (expression r t)) f out ↔
      Transfer p h ctx id f ∧ out = .ok recv := by
  obtain ⟨e,env,bound,_⟩ := site.outer
  rw [expression_iff site.top site.lex]
  constructor
  · rintro ⟨arrow,free,next⟩
    obtain ⟨inner,it,fresh,eq,rfl⟩ := (capture (ctx := ctx) p env bound).called.mp next
    exact ⟨⟨_,_,_,free,fresh,eq⟩,rfl⟩
  · rintro ⟨⟨arrow,inner,it,free,fresh,rfl⟩,rfl⟩
    exact ⟨_,free,(capture (ctx := ctx) p env bound).called.mpr ⟨_,_,fresh,rfl,rfl⟩⟩

theorem Transfer.retains (move : Transfer p h ctx id f) (env : h.envs id = some e) :
    f.envs id = some e := by
  obtain ⟨arrow,inner,it,_,fresh,rfl⟩ := move
  exact (fresh.grows (p.closureAt h ctx id) arrow _).2 id e env

theorem CallSite.finished (site : CallSite h ctx id recv) (p : ReturnsThis opts t)
    (move : Transfer p h ctx id f) :
    Runs machine h (evaluateFunctionStatementList r (body r t)) f (.ok (.returnValue recv)) := by
  obtain ⟨e,env,_,empty⟩ := site.outer
  have expr := (site.values (initial := initial) (host := host) (policy := policy)
      (r := r) p).mpr ⟨move,rfl⟩
  have stmt : Runs machine h (body r t).run f (.ok (.returnValue recv)) := by
    change Runs _ _ (sequence [returnStatement r (some (expression r t))]) _ _
    rw [StatementAudit.one]
    exact expr.bind_normal .done
  have dispose : Runs machine f (resourcesOf id) f (.ok []) := by
    have read : Runs machine f (resourcesOf id) f (.ok e.resources) :=
      .step (.readEnv (move.retains env)) (.step .resolve .done)
    rwa [empty] at read
  simp only [evaluateFunctionStatementList,Bind.bind]
  refine EnvironmentRecords.context_iff.mpr ⟨ctx,site.top,?_⟩
  refine EnvironmentRecords.required_iff.mpr ⟨id,site.lex,?_⟩
  exact (Conventions.completed_record r stmt).bind_normal (dispose.bind_normal .done)

theorem prepared (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (recv : Value) (obj it : ObjectId) :
    CallSite (ready h r fn s id recv obj it) (context r fn s id) id recv :=
  ⟨rfl,rfl,initialized fn s recv obj,EnvironmentRecords.at_store,rfl,rfl⟩

structure Activation (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (recv : Value) (obj it : ObjectId) (p : ReturnsThis opts t) (f : Heap) : Prop where
  env : h.envs id = none
  args : h.objects obj = none
  iterator : (withArgs h r obj).objects it = none
  generator : h.generators it = none
  move : Transfer p (ready h r fn s id recv obj it) (context r fn s id) id f

variable {p : ReturnsThis opts t}

theorem evaluate (shape : Strict s) (run : Activation h r fn s id recv obj it p f) :
    Runs machine (boundHeap h r fn s id recv)
      (evaluateFunctionBody r fn s ⟨[],body r t⟩ []) f (.ok recv) := by
  have setup : Runs machine (boundHeap h r fn s id recv)
      (functionDeclarationInstantiation r fn s ⟨[],body r t⟩ [])
      (ready h r fn s id recv obj it) (.ok ()) := by
    rw [fdi shape _ rfl rfl rfl]
    exact populate_run run.args run.iterator run.generator
  have doneCall := (prepared h r fn s id recv obj it).finished (initial := initial)
    (host := host) (policy := policy) (r := r) p run.move
  simp only [evaluateFunctionBody,shape.field,shape.goal,shape.sync]
  exact setup.bind_normal (doneCall.bind_normal .done)

/-- From an ordinary function's actual [[Call]], including its fresh
environment, unmapped arguments, both parameter iterators and cleanup.
The lexical-this arrow returned the original receiver unchanged. -/
theorem invoked (live : h.objects fn = some c) (tag : c.flavor = .function s)
    (home : c.realm = some r) (shape : Strict s)
    (compiled : compileFunction r s opts = .ok ⟨[],body r t⟩)
    (run : Activation h r fn s id recv obj it p f) :
    Runs machine h (invoke fn (.call recv [])) (atStack f h.contexts) (.ok recv) := by
  refine Conventions.method_iff.mpr
    ⟨c,_,live,InvariantAudit.Callable.call_dispatch tag home compiled _ _ _,?_⟩
  have prep : Runs machine h (prepareForOrdinaryCall r fn s none)
      (EnvironmentRecords.store h id (.function (raw fn s))) (.ok (context r fn s id)) := by
    simp only [prepareForOrdinaryCall,shape.mode]
    exact .step (.newEnv run.env) .done
  simp only [ordinaryCall,shape.ordinary,Bind.bind]
  refine prep.bind_normal (GlobalAudit.restored.mpr ⟨f,?_,rfl⟩)
  apply Runs.expose_normal
  exact (binds shape).run.bind_normal (evaluate shape run)

end Ecma262.Runtime.Tail.Resources.Mixed

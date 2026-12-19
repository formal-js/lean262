module

public import Ecma262.Runtime.Tail.Resources.TerminalsRecords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked)
open Effects (released)
open Mixed (created destination)
open ArrowAudit (closure)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {h m f : Heap} {δ : Dispatch} {ctx : ExecutionContext} {ys : ContextStack}
  {id : EnvId} {r initial : Realm} {fn : ObjectId} {t : OrdinaryFunctionSyntax}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {stmt : BodyCode} {env : FunctionEnv}
local notation "machine" => ecmaDispatch initial opts host policy

private theorem fixed {e : Environment} {out : Outcome Value}
    (go : Runs δ h (getThisBinding e) f out) : f = h := by
  have absent {out : Outcome Value} (bad : Runs δ h (required none) f out) : f = h := by
    obtain ⟨_,contra,_⟩ := EnvironmentRecords.issued bad
    contradiction
  have result {out : Outcome Value} {answer : Result Value}
      (read : Runs δ h (Program.fromResult answer) f out) : f = h := by
    cases answer <;> cases read <;> rfl
  cases e <;> first | exact absent go | skip
  all_goals first | (cases go; rfl) | skip
  rw [getThisBinding] at go
  split at go
  · exact result go
  · exact absent go

theorem current_this : Preserves δ h resolveThisBinding := by
  refine ⟨.of_stable .resolveThis,?_⟩
  intro f out run
  obtain ⟨j,e,_,read⟩ := EnvironmentRecords.resolve_this_iff.mp run
  rw [fixed read]
  exact fun old => old

private theorem clean (found : h.envs id = some (.function env)) (empty : env.resources = []) :
    TemplateAudit.Exact δ h (resourcesOf id) h [] := by
  intro m ans
  simp only [resourcesOf,Bind.bind,EnvironmentRecords.read_at found,EnvironmentRecords.required_iff]
  constructor
  · rintro ⟨⟨d,write⟩,eq,done⟩
    cases eq
    cases done
    exact ⟨rfl,congrArg Except.ok empty⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,by rw [← empty]; exact .done⟩

/-- The saved function environment is read for disposal even if the
tail expression has released its frame. No resource is silently skipped.
The body may throw or allocate and its completion handler may materialize
a native error. -/
theorem statement_list (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some id)
    (body : Flex δ h (completed r stmt.run))
    (clear : ∀ {m v}, Runs δ h (completed r stmt.run) m (.ok v) →
      ∃ e, m.envs id = some (.function e) ∧ e.resources = []) :
    Flex δ h (evaluateFunctionStatementList r stmt) := by
  intro ys f out agree run
  simp only [evaluateFunctionStatementList,Bind.bind,EnvironmentRecords.context_iff] at run ⊢
  obtain ⟨c,first,go⟩ := run
  rw [top] at first
  cases first
  obtain ⟨i,slot,work⟩ := EnvironmentRecords.required_iff.mp go
  rw [lex] at slot
  cases slot
  have main : Flex δ h (do
      let v ← completed r stmt.run
      disposeResources r (← resourcesOf id) v) := by
    apply body.bind
    intro m v exec
    obtain ⟨e,stored,empty⟩ := clear exec
    intro t g ans eq last
    rw [show (do disposeResources r (← resourcesOf id) v) =
        Program.bind (resourcesOf id) (fun z => disposeResources r z v) from rfl] at last ⊢
    rw [ProxyAudit.exact_bind (clean stored empty)] at last
    cases last
    refine ⟨_,eq,?_⟩
    rw [ProxyAudit.exact_bind (clean (h := stacked m t) stored empty)]
    exact .done
  obtain ⟨zs,eq,moved⟩ := main agree work
  exact ⟨zs,eq,ctx,agree.top.symm.trans top,
    EnvironmentRecords.required_iff.mpr ⟨id,lex,moved⟩⟩

/-- The arrow's [[ScriptOrModule]] depends on the caller's active
script, even when its immediately enclosing execution context has none.
Keep both cell construction and the subsequent name update. -/
theorem create_shift (agree : Agreement h.contexts ys) (ctx : ExecutionContext)
    (id : EnvId) (t : OrdinaryFunctionSyntax) (fn : ObjectId) :
    created (stacked h ys) ctx id t fn = stacked (created h ctx id t fn) ys := by
  simp only [created,ArrowAudit.installed,ArrowAudit.cell,FunctionDefinitionAudit.created,
    FunctionDefinitionAudit.functionCell,FunctionDefinitionAudit.freshCell,
    FunctionDefinitionAudit.slots,stacked,agree.active]
  rfl

/-- A nested anonymous arrow is created on this very path, with the
fresh identity chosen by the executing program. It is called only after
PrepareForTailCall. The endpoint premise is about that one live arrow. -/
theorem nested (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some id)
    (callee : ∀ fn, h.objects fn = none →
      Callee machine (destination h ctx id t fn) ⟨fn,.undefined,[]⟩) :
    Preserves machine h (evalValue r (Mixed.expression r t)) := by
  constructor
  · intro ys f out agree go
    obtain ⟨fn,free,step⟩ := (Mixed.expression_iff top lex).mp go
    have eq : Agreement (destination h ctx id t fn).contexts (releaseTop ys) := Effects.release agree
    obtain ⟨back,run⟩ := (callee fn free).moves eq.active step
    refine ⟨_,back.symm ▸ eq,(Mixed.expression_iff
      (h := stacked h ys) (agree.top.symm.trans top) lex).mpr ⟨fn,free,?_⟩⟩
    rw [create_shift agree]
    exact run
  · intro f out go
    obtain ⟨fn,free,step⟩ := (Mixed.expression_iff top lex).mp go
    intro i e stored
    exact (callee fn free).records step stored

end Ecma262.Runtime.Tail.Resources.Terminals

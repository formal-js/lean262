module

public import Ecma262.Runtime.GeneratorFunctionsExecution

@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open Grammar GeneratorDefinitionAudit ScriptSyntax
open FunctionDefinitionAudit (slots)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {caller r : Realm} {opts : Options} {host : Host}
    {policy : Option Sort.Policy} {s : FunctionSlots} {h f : Heap} {fn : ObjectId}
    {ctx : ExecutionContext} {k : GeneratorDefinitionAudit.Kind} {p : Parts} {node : Node}
    {cfg : Config} {path : List Nat} {params : List Parameter} {program body : ScriptBody}
    {scope : EnvId} {priv : Option PrivateEnv}

theorem children (layout : Layout k node p) (complete : fullyRefined node = true) :
    p.params.symbol = some .FormalParameters ∧ p.body.symbol = some (bodyTag k.asynchronous) ∧
    runtimeCoversReady node = true ∧ runtimeCoversReady p.params = true ∧
    runtimeCoversReady p.body = true := by
  have yes {n : Node} (good : fullyRefined n = true) : runtimeCoversReady n = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete good,good]
  have below := (Supplemental.complete_iff _).mp complete |>.2
  have ps : p.params ∈ node.children := by
    refine ((List.mem_filter (p := fun n : Node => n.symbol.isSome)).mp ?_).1
    rw [layout.nodes]
    simp
  have code : p.body ∈ node.children := by
    refine ((List.mem_filter (p := fun n : Node => n.symbol.isSome)).mp ?_).1
    rw [layout.nodes]
    simp
  refine ⟨?_,?_,yes complete,yes (below p.params ps),yes (below p.body code)⟩
  · cases layout <;> assumption
  · change p.body.symbol = some k.body; cases layout <;> assumption

/-- Parameter and body translations from the enclosing declaration are
reused for invocation. Generator bodies never start in tail position,
including in strict code. -/
theorem reentry (layout : Layout k node p) (complete : fullyRefined node = true)
    (child : Child ctx.realm opts cfg path p params program)
    (config : ∃ strict goal annex, cfg = FunctionDefinitionAudit.sourceConfig ctx.realm strict goal annex)
    (legacy : withLegacySites (p.inner cfg) opts p.body (1::path) program = .ok body)
    (info : Ready f fn ctx.realm (slots h ctx (p.syntaxTree k cfg node path) false scope priv)) :
    compileFunction ctx.realm (slots h ctx (p.syntaxTree k cfg node path) false scope priv) opts =
      .ok ⟨params,body.denote ctx.realm⟩ := by
  obtain ⟨ps,tag,_,readyP,readyB⟩ := children layout complete
  have settings : (slots h ctx (p.syntaxTree k cfg node path) false scope priv).config ctx.realm =
      p.inner cfg := by
    obtain ⟨strict,goal,annex,rfl⟩ := config
    simp [slots,FunctionSlots.config,Parts.syntaxTree,Parts.inner,SourceFlags.ofConfig,
      FunctionDefinitionAudit.sourceConfig]
  apply compile (program := program) info
  · rw [settings]
    change translateBody _ _ _ p.params (0::path) = _
    simp only [translateBody,readyP,Bool.not_true,Bool.false_eq_true,ite_false]
    have tail : Tail.functionRoot (p.inner cfg).strict p.params = false := by
      rw [Tail.functionRoot,ps]
      cases (p.inner cfg).strict <;> rfl
    rw [tail]
    exact child.1
  · rw [settings]
    change translateBody _ _ _ p.body (1::path) = _
    simp only [translateBody,readyB,Bool.not_true,Bool.false_eq_true,ite_false]
    have tail : Tail.functionRoot (p.inner cfg).strict p.body = false := by
      rw [Tail.functionRoot,tag]
      cases (p.inner cfg).strict <;> cases k.asynchronous <;> rfl
    rw [tail]
    exact child.2
  · rw [settings]
    exact legacy

/-- Successful evaluation of the actual declaration factory recovered
from the script compiler, followed by any normal public call. -/
theorem declaration_call {decl : ScriptBody} {factory : IR.FunctionDecl}
    {id : JSString}
    (layout : Layout k node p) (form : k.declaration = true)
    (complete : fullyRefined node = true) (child : Child ctx.realm opts cfg path p params program)
    (config : ∃ strict goal annex, cfg = FunctionDefinitionAudit.sourceConfig ctx.realm strict goal annex)
    (legacy : withLegacySites (p.inner cfg) opts p.body (1::path) program = .ok body)
    (top : h.contexts.head? = some ctx)
    (translated : translateBody ctx.realm cfg opts node path = .ok (.body decl))
    (vars : decl.variables = [.function id factory])
    (ran : Runs (ecmaDispatch caller opts host policy) h (factory.instantiate scope priv) f (.ok fn)) :
    let s := slots h ctx (p.syntaxTree k cfg node path) false scope priv
    let δ := ecmaDispatch caller opts host policy
    Compilable cfg k p program ∧ id = p.name.getD syntheticDefault ∧
    (∃ proto, Instance f fn ctx.realm s (ctx.realm.generatorFunctionProto k.asynchronous)
      (p.name.getD (lit "default")) proto ctx.realm) ∧
    ∀ recv args after v,
      (Runs δ f (call (.object fn) recv args) after (.ok v) ↔
        Call δ f fn ctx.realm s ⟨params,body.denote ctx.realm⟩ recv args after v) := by
  intro s δ
  obtain ⟨_,tag,ready,_⟩ := children layout complete
  obtain ⟨allowed,eq⟩ := (layout.translation ready child).mp translated
  simp only [result,form,ite_true] at eq
  cases eq
  cases vars
  obtain ⟨_,made,eq⟩ := (declaration_iff top _ _ _ _).mp ran
  cases eq
  obtain ⟨text,proto,units,info⟩ := literal made tag
  have value : text = p.name.getD (lit "default") := Subtype.ext units
  subst text
  have actual := reentry layout complete child config legacy info.ready
  exact ⟨allowed,rfl,⟨proto,info⟩,fun recv args _ _ => info.ready.normal actual recv args⟩

end Ecma262.Runtime.GeneratorFunctions

module

public import Ecma262.Runtime.FunctionDefinitionAudit.Agreement
public import Ecma262.Runtime.FunctionDefinitionAudit.Expression

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open ParameterAudit (Compiled Metadata)

variable {k : Kind} {d : Definition k} {r : Realm} {opts : Options} {cfg : Config}
  {path : List Nat} {name : Option JSString} {ps : List Parameter} {program : ScriptBody}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ready (complete : fullyRefined d.node = true) :
    runtimeCoversReady d.node = true ∧ runtimeCoversReady d.params = true ∧
      runtimeCoversReady d.body = true := by
  have done {n : Node} (good : fullyRefined n = true) : runtimeCoversReady n = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete good,good]
  have below := (Supplemental.complete_iff _).mp complete |>.2
  refine ⟨done complete,done (below d.params ?_),done (below d.body ?_)⟩
  all_goals simp [Definition.node,Definition.children,Node.children]

theorem body_translate (complete : fullyRefined d.node = true) :
    translateBody r (d.inner cfg) opts d.body (1::path) = d.bodyTranslation r opts cfg path := by
  rw [translateBody,(ready complete).2.2]
  rfl

def sourceConfig (r : Realm) (strict moduleGoal annexB : Bool) : Config :=
  {strict,moduleGoal,annexB := r.browser || annexB}

theorem settings (ctx : ExecutionContext) (h : Heap) (d : Definition k)
    (strict moduleGoal annexB : Bool) (path : List Nat) (env : EnvId) (priv : Option PrivateEnv) :
    let cfg := sourceConfig ctx.realm strict moduleGoal annexB
    (slots h ctx (d.tree cfg path) false env priv).config ctx.realm = d.inner cfg := by
  intro cfg
  simp [slots,FunctionSlots.config,Definition.tree,Definition.inner,SourceFlags.ofConfig,
    cfg,sourceConfig]

theorem reentry (h : Heap) (ctx : ExecutionContext) (env : EnvId) (priv : Option PrivateEnv)
    (restored : (slots h ctx (d.tree cfg path) false env priv).config ctx.realm = d.inner cfg)
    (params : translateBody ctx.realm (d.inner cfg) opts d.params (0::path) = .ok (.params ps))
    (body : translateBody ctx.realm (d.inner cfg) opts d.body (1::path) = .ok (.body program)) :
    compileFunctionData ctx.realm (slots h ctx (d.tree cfg path) false env priv) opts =
      (do return ⟨ps,← withLegacySites (d.inner cfg) opts d.body (1::path) program⟩) := by
  unfold compileFunctionData
  rw [restored]
  dsimp only [slots,Definition.tree]
  rw [params]
  cases k <;> simp only [Kind.async,Definition.body,Kind.code,ParameterAudit.Frame.node] at body ⊢
  all_goals
    dsimp only [Bind.bind,Except.bind]
    rw [body]
    rfl

/-- All checks determining the definition's acceptance are expressed
using the parsed subtrees and the translated body. -/
structure Operands (d : Definition k) (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) (name : Option JSString) (program : ScriptBody) : Prop where
  binding : d.binding cfg = .ok name
  inputs : ParameterAudit.inputs r opts (d.inner cfg) (0::path) d.params
  body : d.bodyTranslation r opts cfg path = .ok (.body program)
  labels : validLabelsFor (d.inner cfg) d.body = true
  noBreak : program.freeBreak = false
  noContinue : program.freeContinue = false
  scope : program.namesValid = true
  locals : lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name)

theorem Valid.agreement (valid : Valid d) (complete : fullyRefined d.node = true)
    (operands : Operands d r opts cfg path name program) :
    ∃ ps, Metadata .FormalParameters d.formals ps ∧
      SourceCode.checkFunction cfg d.node =
        (if d.conflict cfg ps program then .error .syntaxError else .ok ()) ∧
      translateBody r cfg opts d.node path =
        (if d.conflict cfg ps program then .error .syntaxError else .ok (d.result cfg path name)) := by
  obtain ⟨ps,params⟩ := valid.formals.compiles operands.inputs
  exact ⟨ps,params.toMetadata,at_definition (name_valid operands.binding) params.toMetadata
    operands.locals,(compilation (ready complete).1 operands.binding params.program operands.body).trans
      (validation name path operands.labels operands.noBreak operands.noContinue operands.scope)⟩

theorem Valid.reenter (valid : Valid d) (complete : fullyRefined d.node = true)
    (ctx : ExecutionContext) (h : Heap) (env : EnvId) (priv : Option PrivateEnv)
    (restored : (slots h ctx (d.tree cfg path) false env priv).config ctx.realm = d.inner cfg)
    (operands : Operands d ctx.realm opts cfg path name program)
    (accepted : SourceCode.checkFunction cfg d.node = .ok ()) :
    ∃ ps, Metadata .FormalParameters d.formals ps ∧
      translateBody ctx.realm cfg opts d.node path = .ok (d.result cfg path name) ∧
      compileFunctionData ctx.realm (slots h ctx (d.tree cfg path) false env priv) opts =
        (do return ⟨ps,← withLegacySites (d.inner cfg) opts d.body (1::path) program⟩) := by
  obtain ⟨ps,params⟩ := valid.formals.compiles operands.inputs
  have static := at_definition (name_valid operands.binding) params.toMetadata operands.locals
  rw [accepted] at static
  split at static
  · contradiction
  rename_i ok
  have dup : d.duplicates cfg ps = false := by
    simp only [Definition.conflict,Bool.or_eq_true,not_or] at ok
    exact Bool.eq_false_iff.mpr ok.1.1.1.2
  have compiled := params.translation valid.formals (ready complete).2.1
  change translateBody _ _ _ d.params _ =
    (if d.duplicates cfg ps then .error .syntaxError else .ok (.params ps)) at compiled
  rw [dup] at compiled
  refine ⟨ps,params.toMetadata,?_,reentry h ctx env priv restored compiled
    ((body_translate complete).trans operands.body)⟩
  rw [compilation (ready complete).1 operands.binding params.program operands.body,
    validation name path operands.labels operands.noBreak operands.noContinue operands.scope,
    ite_eq_right ok]

end Ecma262.Runtime.FunctionDefinitionAudit

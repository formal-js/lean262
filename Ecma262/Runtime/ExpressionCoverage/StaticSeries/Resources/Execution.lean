module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
open Grammar ScriptSyntax ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {x code : Node} {path : List Nat} {parts : List ScriptBody}
    {δ : Dispatch} {h f : Heap} {res : Outcome Completion} {program : ScriptBody}

theorem Disposable.effects (d : Disposable ctx x path tail program) (δ : Dispatch) :
    program.usingDecl = true ∧ ∃ kind items, DeclarationAudit.disposing kind = true ∧
      DeclarationAudit.accepted kind items = true ∧
      program.lexical = (DeclarationAudit.names items).map (fun n => ⟨n,true⟩) ∧
      run δ (program.run ctx.realm) = DeclarationAudit.steps
        (DeclarationAudit.lexical δ ctx.realm ctx.cfg.strict (DeclarationAudit.mode ctx.realm kind))
        (.normal none) ((bindingItems items).map (·.denote ctx.realm)) := by
  obtain ⟨kind,items,dispose,good,rfl⟩ := d.action
  refine ⟨dispose,kind,items,dispose,good,?_,?_⟩
  · cases kind <;> first | contradiction | rfl
  · change run δ (lexicalDeclaration ctx.realm ctx.cfg.strict
      (IR.Dispose.denoteOpt ctx.realm (DeclarationAudit.disposal kind))
      (IR.Binding.denoteAll ctx.realm (bindingItems items))) = _
    rw [DeclarationAudit.disposal_denote,IR.Binding.denoteAll_eq]
    exact DeclarationAudit.lexical_statement _

theorem Filled.names (cert : Filled ctx code path parts) :
    lexicallyDeclaredNames code = .ok ((ScriptBody.list parts).lexical.map LexicalName.name) ∧
    varDeclaredNames code = .ok ((ScriptBody.list parts).variables.flatMap IR.VarDecl.names) := by
  obtain ⟨ts,ρ,us,σ,list,rfl,result⟩ := cert.items
  obtain ⟨st,env,ns,rfl⟩ := result.shape
  obtain ⟨l,el,ll,vl⟩ := result.matched
  unfold lexicallyDeclaredNames varDeclaredNames
  have eq : Declarations.scopes (sectionBody ts ρ us σ (.production .StatementList st env ns)) =
      .ok (Declarations.Scopes.same l.top) := by
    change (do return Declarations.Scopes.same (← Declarations.scopes _).top :
      Declarations.Result) = _
    rw [el]; rfl
  rw [eq]
  exact ⟨ll,vl⟩

theorem Filled.tag (cert : Filled ctx code path parts) :
    code.symbol = some .ClassStaticBlockBody := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := cert.items
  rfl

theorem Filled.translated (cert : Filled ctx code path parts) :
    translateBody ctx.realm ctx.cfg ctx.opts code path = .ok (.body (.list parts)) := by
  have full := cert.valid.complete
  have covers : runtimeCoversReady code = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete full,full]
  have off : Tail.functionRoot ctx.cfg.strict code = false := by
    rw [Tail.functionRoot,cert.tag]
    cases ctx.cfg.strict <;> rfl
  simp only [translateBody,covers,Bool.not_true,Bool.false_eq_true,ite_false,off]
  exact cert.compiled

def sequenceEffect (δ : Dispatch) (r : Realm) (parts : List ScriptBody) : Effect Completion :=
  fun h f res => match res with
  | .ok (.normal w) => StatementAudit.Through δ h none (parts.map (·.run r)) f w
  | _ => StatementAudit.Stopped δ h (parts.map (·.run r)) none f res

theorem run_list (r : Realm) (parts : List ScriptBody) :
    run δ ((ScriptBody.list parts).run r) = sequenceEffect δ r parts := by
  rw [show (ScriptBody.list parts).run r = sequence (parts.map (·.run r)) by
    simp [ScriptBody.list,ScriptBody.run,IR.Stmt.denote,List.map_map,Function.comp_def]]
  funext h f res
  exact propext StatementAudit.sequence_iff

def execute (δ : Dispatch) (r : Realm) (init : Program Unit)
    (parts : List ScriptBody) : Effect Value :=
  followed (run δ init) fun _ =>
  followed (ArgumentAudit.inspect (sequenceEffect δ r parts) (LoopAudit.reify r)) fun result =>
  followed ClassAudit.current fun active =>
  followed (run δ (required active.lexical)) fun env =>
  followed (run δ (resourcesOf env)) fun stack =>
  followed (Disposal.walk δ r none stack.reverse false false result) ClassAudit.finishBlock

/-- The list is checked at the original class element address and
compiled again at the synthetic body's own address. Disposal uses the
actual post-body environment for both normal and abrupt completions. -/
theorem Additional.recompile (cert : Additional ctx x code) (path : List Nat)
    (aligned : Classes.Fields.closureConfig ctx.realm (.ofConfig ctx.cfg) = ctx.cfg)
    (active : ExecutionContext) (env : EnvId) (stack : ContextStack) :
    let slots := ClassAudit.synthetic code path (.ofConfig ctx.cfg) active env stack
    ∃ checked parts, Filled ctx code (2::path) checked ∧ Filled ctx code (1::path) parts ∧
      compileFunction ctx.realm slots ctx.opts = .ok ⟨[],(ScriptBody.list parts).denote ctx.realm⟩ ∧
      ∀ δ fn args, run δ (evaluateFunctionBody ctx.realm fn slots
          ⟨[],(ScriptBody.list parts).denote ctx.realm⟩ args) =
        execute δ ctx.realm (functionDeclarationInstantiation ctx.realm fn slots
          ⟨[],(ScriptBody.list parts).denote ctx.realm⟩ []) parts := by
  intro slots
  have same : slots.config ctx.realm = ctx.cfg := aligned
  obtain ⟨_,checked⟩ := cert.bodies (2::path)
  obtain ⟨parts,body⟩ := cert.bodies (1::path)
  refine ⟨_,_,checked,body,?_,?_⟩
  · apply ClassAudit.compile_static rfl rfl body.tag rfl
    · rfl
    · rw [same]
      exact body.translated
  · intro δ fn args
    rw [ClassAudit.run_static_body args _ rfl body.tag,Disposal.static]
    simp only [show ∀ b : ScriptBody, (b.denote ctx.realm).run = b.run ctx.realm from fun _ => rfl,
      run_list,execute]

end Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources

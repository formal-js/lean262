module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Authority
public import Ecma262.Runtime.ExpressionCoverage.Weak.Check
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}

/-- A path whose actual source mode is at least as strict as the
compilation mode. The weaker case arises in the expression induction. -/
def Site (ctx : Context) (x : Node) : Prop :=
  ∃ entry src n path, CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n ∧
    occurrence n path = some x ∧ AtMode ctx entry n path ∧ Aligned ctx entry

theorem Site.down (p : Site ctx x) (pos : Within x y) : Site ctx y := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := p
  obtain ⟨_,sub⟩ := pos
  exact ⟨_,_,_,_,ok,occurrence_append found sub,
    fun strict => Directive.extend found sub _ _ (mode strict),same⟩

theorem Site.enter (p : Site ctx x) (on : Directive.Enters x y) :
    Site (Classes.strict ctx) y := by
  obtain ⟨_,_,_,_,ok,found,_,same⟩ := p
  obtain ⟨_,loc,forced⟩ := on.trans ⟨_,found⟩
  refine ⟨_,_,_,_,ok,loc,fun _ => forced _ _,?_⟩
  unfold Aligned Classes.strict
  rw [same]

theorem Site.cert (p : Site ctx x) : Flow.Certified ctx x := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := p
  exact Flow.permissions ok found mode same

theorem Site.checked (p : Site ctx x) (funTag : x.symbol ≠ some .FunctionBody)
    (classTag : x.symbol ≠ some .ClassTail) : checkFunction ctx.cfg x = .ok () := by
  obtain ⟨entry,_,n,_,ok,found,mode,same⟩ := p
  have checked := ok.checks
  have complete := ok.complete
  unfold checkTreeMode at checked
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at checked
  obtain ⟨q,query⟩ := Classes.mode_at found (entry.origin.initial n) false
  have seen := checked_at checked.2.2 found query
  have pass : checkFunction {entry.config (sourceFeatures ctx.realm ctx.opts) with strict := q} x = .ok () := by
    split at seen <;> first | contradiction | exact seen
  have eq : checkFunction {ctx.cfg with strict := q} x = .ok () := by rw [same]; exact pass
  cases q
  · have off : ctx.cfg.strict = false := by
      cases strict : ctx.cfg.strict
      · rfl
      have on := mode strict
      have sameMode : outer entry (sourceFeatures ctx.realm ctx.opts) n = entry.origin.initial n := by
        rcases entry with _|_|(_|u) <;> simp [outer,Entry.config,Entry.goal,Entry.origin,StrictOrigin.initial,show (NT.Script == NT.Module) = false from rfl]
      rw [sameMode] at on
      rw [on] at query; contradiction
    rw [← off] at eq
    exact eq
  · exact Weak.check eq

theorem Site.identifier (p : Site ctx (f.node .BindingIdentifier))
    (bound : Pass (boundNames (f.node .BindingIdentifier))) :
    ∃ name, boundNames (f.node .BindingIdentifier) = .ok [name] ∧
      identifierStringValue (f.node .BindingIdentifier) = some name ∧
      validIdentifier (ctx.cfg.strict || ctx.cfg.moduleGoal) ctx.cfg.moduleGoal
        (f.node .BindingIdentifier) = true := by
  obtain ⟨entry,_,n,_,ok,found,mode,same⟩ := p
  obtain ⟨q,stmt,_,lower⟩ := Flow.validation_at ok found mode same (.self _)
  change (if validIdentifier (ctx.cfg.moduleGoal || q) ctx.cfg.moduleGoal (f.node .BindingIdentifier)
    then .ok () else .error .syntaxError : ModuleResult Unit) = .ok () at stmt
  rw [Bool.or_comm ctx.cfg.moduleGoal] at stmt
  split at stmt <;> try contradiction
  rename_i valid
  obtain ⟨_,names⟩ := bound
  obtain ⟨_,_,parsed⟩ := ok.syntaxTree
  obtain ⟨id,rfl,dec⟩ := Hoistable.id_same parsed found rfl names
  refine ⟨id,names,dec,Weak.identifier ?_ valid⟩
  cases q
  · rw [lower rfl]; exact Bool.le_refl _
  · simp

theorem Site.binder (p : Site ctx (f.node .BindingIdentifier))
    (bound : Pass (boundNames (f.node .BindingIdentifier))) :
    ParameterAudit.inputs ctx.realm ctx.opts ctx.cfg path (f.node .BindingIdentifier) := by
  obtain ⟨name,names,dec,valid⟩ := p.identifier bound
  exact ⟨name,names,DeclarationAudit.compile_id valid
    (Weak.identifier (by cases ctx.cfg.strict <;> simp) valid) dec⟩

theorem Site.parameters {nt : NT} (p : Site ctx (f.node nt))
    (layout : ParameterAudit.Layout nt f)
    (part : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (names : Pass (boundNames (f.node nt)))
    (more : Hoistable.operands ctx.realm ctx.opts ctx.cfg path (f.node nt)) :
    ParameterAudit.inputs ctx.realm ctx.opts ctx.cfg path (f.node nt) :=
  ModuleParameters.layout_inputs (fun pos pass => (p.down pos).binder pass)
    layout part (.self _) names more

theorem scriptSite (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n path = some x)
    (q : ctx.cfg.strict = false ∨ atPath (scriptIsStrict n) n path = some ctx.cfg.strict)
    (same : Aligned ctx .script) : Site ctx x := by
  refine ⟨.script,_,_,_,CheckedTree.of_accepted ok,found,?_,same⟩
  intro strict
  rw [Flow.scriptMode]
  rcases q with off|on
  · simp [off] at strict
  · rw [on,strict]

theorem rootScript {r : Realm} {opts : Options}
    (ok : Accepted .script (sourceFeatures r opts) src n) : Site (script r opts n) n := by
  refine ⟨.script,_,_,[],CheckedTree.of_accepted ok,rfl,?_,?_⟩
  · intro strict
    rw [Flow.scriptMode]
    change scriptIsStrict n = true at strict
    rw [strict]
    exact inherited (path := []) (root := n) rfl false
  · simp [Aligned,script,StatementAudit.config,StatementAudit.base,Entry.config,Entry.goal,sourceFeatures]

theorem moduleSite (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n path = some x)
    (same : Aligned ctx .module) : Site ctx x := by
  refine ⟨.module,_,_,_,CheckedTree.of_accepted ok,found,?_,same⟩
  intro _
  exact inherited found false

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

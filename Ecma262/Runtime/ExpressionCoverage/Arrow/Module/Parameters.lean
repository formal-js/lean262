module

public import Ecma262.Runtime.ExpressionCoverage.Descent
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ModuleParameters
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ParameterAudit
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands id_same)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node}
    {nt : NT} {f : Frame} {path : List Nat} {features : Features}

/-- A position actually reached inside a module inherits strict mode
at every depth. In particular an arrow's temporary pending flag cannot
turn off strictness in its parameters. -/
theorem strict_at (found : occurrence n path = some x) : atPath true n path = some true :=
  AnnexC.inherited found false

theorem statement (ok : Accepted .module features src n) (found : occurrence n path = some x) :
    validStatementNode (Entry.module.config features)
      features.callTargets features.catchVariables x = .ok () := by
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  exact ((sequence_ok _ _).mp (checked_at statements found (strict_at found))).1

theorem identifier (ok : Accepted .module (sourceFeatures r opts) src n)
    (strict : cfg.strict = true) (mod : cfg.moduleGoal = true)
    (pos : Within n (f.node .BindingIdentifier))
    (bound : Pass (boundNames (f.node .BindingIdentifier))) :
    inputs r opts cfg path (f.node .BindingIdentifier) := by
  obtain ⟨address,found⟩ := pos
  have check := statement ok found
  change (if validIdentifier true true (f.node .BindingIdentifier)
    then .ok () else .error .syntaxError : ModuleResult Unit) = .ok () at check
  split at check <;> try contradiction
  rename_i valid
  obtain ⟨_,names⟩ := bound
  obtain ⟨id,rfl,dec⟩ := id_same ok.parsed found rfl names
  exact ⟨id,names,DeclarationAudit.compile_id (by rw [strict,mod];exact valid)
    (by rw [strict,mod];exact valid) dec⟩

private theorem named {b : Frame}
    (pos : Within n (.production .FormalParameter ts ρ [.production .BindingElement us σ
      [.production .SingleNameBinding vs τ (b.node .BindingIdentifier :: extra)]])) :
    Within n (b.node .BindingIdentifier) :=
  pos.trans ⟨[0,0,0],rfl⟩

/-- Parameter recursion only needs a proof at each identifier occurrence.
The caller supplies the source goal and the mode used to check that name. -/
theorem layout_inputs
    (binding : ∀ {f : Frame} {path : List Nat}, Within n (f.node .BindingIdentifier) →
      Pass (boundNames (f.node .BindingIdentifier)) →
      inputs r opts cfg path (f.node .BindingIdentifier))
    (layout : Layout nt f)
    (part : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (pos : Within n (f.node nt)) (names : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    inputs r opts cfg path (f.node nt) := by
  induction layout generalizing path with
  | empty => exact True.intro
  | formal elem =>
    cases elem with
    | named =>
      exact ⟨⟨⟨binding (named pos) names,trivial⟩,trivial⟩,trivial⟩
    | defaultName =>
      exact ⟨⟨⟨binding (named pos) names,more.1.1.2⟩,trivial⟩,trivial⟩
    | pattern | defaultPattern => exact more
  | rest binding =>
    cases binding with
    | @named _ _ _ id _ =>
      have here : Within n (id.node .BindingIdentifier) := pos.trans ⟨[0,1],rfl⟩
      exact ⟨⟨trivial,binding here names,trivial⟩,trivial⟩
    | pattern => exact more
  | first _ ih | onlyRest _ ih | plain _ ih =>
    exact ⟨ih (by decide) (pos.trans ⟨[0],rfl⟩) names more.1,trivial⟩
  | trailing _ _ ih =>
    exact ⟨ih (by decide) (pos.trans ⟨[0],rfl⟩) names more.1,trivial,trivial⟩
  | more _ _ _ first last | withRest _ _ _ first last =>
    refine ⟨first (by decide) (pos.trans ⟨[0],rfl⟩) ?_ more.1,
      trivial,last (by decide) (pos.trans ⟨[2],rfl⟩) ?_ more.2.2.1,trivial⟩
    · exact (Ecma262.Runtime.StatementAudit.Hoistable.names_split (a := _) (b := _) names).1
    · exact (Ecma262.Runtime.StatementAudit.Hoistable.names_split (a := _) (b := _) names).2
  | _ => contradiction

/-- Use the checked identifier restrictions at the exact descendant
of the module, including bindings in rest parameters. Parameter
initializers and destructuring patterns use their own operands. -/
theorem for_layout (ok : Accepted .module (sourceFeatures r opts) src n)
    (strict : cfg.strict = true) (mod : cfg.moduleGoal = true) (layout : Layout nt f)
    (part : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (pos : Within n (f.node nt)) (names : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    inputs r opts cfg path (f.node nt) :=
  layout_inputs (fun pos pass => identifier ok strict mod pos pass) layout part pos names more

end Ecma262.Runtime.ExpressionCoverage.ModuleParameters

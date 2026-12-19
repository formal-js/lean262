module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout
public import Ecma262.Runtime.ParameterAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar SourceCode ScriptSyntax ExpressionCoverage ParameterAudit
open StatementAudit.Hoistable (operands)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {root p b e : Node} {nt : NT} {f : Frame}
  {path : List Nat} {r : Realm} {opts : Options}
  {kind : DynamicKind} {args : List JSString} {text : JSString}
  {source : DynamicSource kind args text}

/-- In a simple sloppy list the duplicate guard does not compute
BoundNames. The binding identifier's own early error still checks
StringValue, including the string length limit. The retained spelling
and the restored span give the same name to the compiler. -/
private theorem identifier (s : ParameterOperands.Supply ctx root)
    (pos : Within root (f.node .BindingIdentifier))
    (v : Valid ctx (f.node .BindingIdentifier)) :
    inputs ctx.realm ctx.opts ctx.cfg path (f.node .BindingIdentifier) :=
  StatementAudit.BindingPatterns.identifier ⟨s.grammar pos,v⟩ s.strict pos s.agree path

/-- Supply identifiers at the exact parameter addresses. The pattern
and initializer cases are the operands of the retained layout. -/
private theorem complete (s : ParameterOperands.Supply ctx root)
    (layout : Layout nt f)
    (kind : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (pos : Within root (f.node nt)) (v : Valid ctx (f.node nt))
    (more : operands ctx.realm ctx.opts ctx.cfg path (f.node nt)) :
    inputs ctx.realm ctx.opts ctx.cfg path (f.node nt) := by
  induction layout generalizing path with
  | empty => exact True.intro
  | formal elem =>
    cases elem with
    | named | defaultName =>
      have binding := ParameterOperands.child v (by decide) (.head _)
      have single := ParameterOperands.child binding (by decide) (.head _)
      have id := ParameterOperands.child single (by decide) (.head _)
      exact ⟨⟨⟨identifier s (pos.trans ⟨[0,0,0],rfl⟩) id,more.1.1.2⟩,trivial⟩,trivial⟩
    | pattern | defaultPattern => exact more
  | rest binding =>
    cases binding with
    | named =>
      have rest := ParameterOperands.child v (by decide) (.head _)
      have id := ParameterOperands.child rest (by decide) (.tail _ (.head _))
      exact ⟨⟨trivial,identifier s (pos.trans ⟨[0,1],rfl⟩) id,trivial⟩,trivial⟩
    | pattern => exact more
  | first _ ih | onlyRest _ ih | plain _ ih =>
    exact ⟨ih (by decide) (pos.trans ⟨[0],rfl⟩)
      (ParameterOperands.child v (by decide) (.head _)) more.1,trivial⟩
  | trailing _ _ ih =>
    exact ⟨ih (by decide) (pos.trans ⟨[0],rfl⟩)
      (ParameterOperands.child v (by decide) (.head _)) more.1,trivial,trivial⟩
  | more _ _ _ first last | withRest _ _ _ first last =>
    exact ⟨first (by decide) (pos.trans ⟨[0],rfl⟩)
        (ParameterOperands.child v (by decide) (.head _)) more.1,
      trivial,last (by decide) (pos.trans ⟨[2],rfl⟩)
        (ParameterOperands.child v (by decide) (.tail _ (.tail _ (.head _)))) more.2.2.1,trivial⟩
  | _ => contradiction

/-- This also recovers the BoundNames, IsSimpleParameterList and
ExpectedArgumentCount equalities without requiring successful translation
or a prior BoundNames result. -/
theorem parameterMetadata {c : Config} {src : Source} {flags : List Argument}
    (parse : ASI.RefinedText c .FormalParameters flags src p)
    (s : ParameterOperands.Supply ctx p) (v : Valid ctx p) (path : List Nat) :
    ∃ ps, ParameterAudit.Translation ctx.realm ctx.opts ctx.cfg path .FormalParameters p ps := by
  obtain ⟨f,rfl,layout⟩ := ParameterAudit.fromText parse (.inl (by decide))
  have more := ParameterOperands.layout s layout (.self _) v path
  exact ParameterAudit.translated_text parse (.inl (by decide))
    (complete s layout (by decide) (.self _) v more)

/-- The first ParseText in CreateDynamicFunction checks precisely the
standalone uniqueness condition. A strict body can impose additional
restrictions later, independently of this translation. -/
theorem standaloneParameters {flags : List Argument} {src : Source}
    (parse : ASI.RefinedText (dynamicParseConfig (sourceFeatures r opts)) .FormalParameters flags src p)
    (pass : checkParameterFragment (sourceFeatures r opts) p = .ok ())
    (s : ParameterOperands.Supply ⟨r,opts,{annexB := r.browser},{annexB := r.browser}⟩ p)
    (v : Valid ⟨r,opts,{annexB := r.browser},{annexB := r.browser}⟩ p) :
    ∃ ps, translateBody r {annexB := r.browser} opts p = .ok (.params ps) := by
  obtain ⟨ps,metadata⟩ := parameterMetadata parse s v []
  refine ⟨ps,?_⟩
  rw [metadata.output]
  have check := pass
  unfold checkParameterFragment at check
  have guard := ((AnnexC.sequence_ok _ _).mp check).2
  change checked (GeneratorDefinition.requiresUniqueParameters false p) ps = _
  cases distinct : GeneratorDefinition.requiresUniqueParameters false p
  · rfl
  · simp only [distinct,ite_true,metadata.names,Bind.bind,Except.bind] at guard
    by_cases valid : (parameterNames ps).Nodup
    · simp [checked,valid]
    · simp only [valid,ite_false] at guard
      contradiction

theorem parameters (ok : DynamicAccepted (sourceFeatures r opts) source p b e)
    (s : ParameterOperands.Supply ⟨r,opts,{annexB := r.browser},{annexB := r.browser}⟩ p)
    (v : Valid ⟨r,opts,{annexB := r.browser},{annexB := r.browser}⟩ p) :
    ∃ ps, translateBody r {annexB := r.browser} opts p = .ok (.params ps) :=
  standaloneParameters ok.parameterParse ok.standaloneParametersValid s v

end Ecma262.Runtime.DynamicCoverage

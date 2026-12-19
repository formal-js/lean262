module

public import Ecma262.Runtime.DynamicCoverage.Fragment
public import Ecma262.Runtime.DynamicCoverage.Parameters

@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
variable {kind : DynamicKind} {texts : List JSString} {text : JSString}
  {source : DynamicSource kind texts text} {p b e : Node}

theorem parameterPieceOf {flags : List Argument}
    (parse : ASI.RefinedText (dynamicParseConfig (sourceFeatures r opts)) .FormalParameters flags src p)
    (pass : checkParameterFragment (sourceFeatures r opts) p = .ok ()) :
    ∃ ps, translateBody r {annexB := r.browser} opts p = .ok (.params ps) := by
  have off : hasUseStrictDirective p = false := by
    obtain ⟨_,_,_,rfl⟩ := shape parse
    rfl
  have first := ((sequence_ok _ _).mp pass).1
  have check : checkTree (dynamicConfig (sourceFeatures r opts) p) (sourceFeatures r opts) p = .ok () := by
    unfold dynamicConfig
    rw [off]; exact first
  obtain ⟨_,s,_,v⟩ := fragment (r := r) (opts := opts) parse check
  unfold context at s v
  rw [off] at s v
  exact standaloneParameters parse pass s.toSupply v

theorem parameterPiece (ok : DynamicAccepted (sourceFeatures r opts) source p b e) :
    ∃ ps, translateBody r {annexB := r.browser} opts p = .ok (.params ps) :=
  parameterPieceOf ok.parameterParse ok.standaloneParametersValid

theorem expressionPieceOf
    (parse : ASI.RefinedText (dynamicParseConfig (sourceFeatures r opts)) kind.expressionGoal [] src e)
    (pass : checkTree (dynamicParseConfig (sourceFeatures r opts)) (sourceFeatures r opts) e = .ok ()) :
    ∃ expr, translateBody r {annexB := r.browser} opts e = .ok (.expr expr) := by
  have off : hasUseStrictDirective e = false := by
    obtain ⟨_,_,_,rfl⟩ := shape parse
    cases kind <;> rfl
  have check : checkTree (dynamicConfig (sourceFeatures r opts) e) (sourceFeatures r opts) e = .ok () := by
    unfold dynamicConfig
    rw [off]; exact pass
  obtain ⟨site,s,inp⟩ := fragment (r := r) (opts := opts) parse check
  have tag : kind.expressionGoal ∈ Functions.kinds := by cases kind <;> decide
  have yes : FunctionLists.expression e = true := by
    have h := Script.at_site (Total.expressionCoverage site) (.self _)
    unfold Script.allowed at h
    rw [inp.tag] at h
    cases kind <;> exact h
  have typed := EvalCoverage.function site inp s tag yes
  obtain ⟨expr,run,_⟩ := typed [] (Tail.functionRoot false e)
  unfold context at run
  rw [off] at run
  refine ⟨expr,?_⟩
  unfold translateBody
  rw [parse.ready]
  exact run

theorem expressionPiece (ok : DynamicAccepted (sourceFeatures r opts) source p b e) :
    ∃ expr, translateBody r {annexB := r.browser} opts e = .ok (.expr expr) :=
  expressionPieceOf (kind := kind) ok.expressionParse ok.expressionValid

/-- The body piece respects the independently parsed body, including
its own directive prologue, declarations and jump targets. -/
theorem bodyPieceOf
    (parse : ASI.RefinedText (dynamicParseConfig (sourceFeatures r opts)) kind.bodyGoal kind.bodyFlags src b)
    (pass : checkTree (dynamicConfig (sourceFeatures r opts) b) (sourceFeatures r opts) b = .ok ()) :
    let cfg : Config := {annexB := r.browser,strict := hasUseStrictDirective b}
    validLabelsFor cfg b = true ∧ ∃ code, translateBody r cfg opts b = .ok (.body code) ∧
      lexicallyDeclaredNames b = .ok (code.lexical.map LexicalName.name) ∧
      varDeclaredNames b = .ok (code.variables.flatMap IR.VarDecl.names) ∧
      code.freeBreak = false ∧ code.freeContinue = false ∧ code.namesValid = true := by
  obtain ⟨site,s,inp⟩ := fragment (r := r) (opts := opts) parse pass
  have tag : kind.bodyGoal ∈ FunctionBody.kinds := by cases kind <;> decide
  have yes : FunctionLists.body Nested.accepts b = true := by
    obtain ⟨_,_,_,rfl⟩ := inp.shape
    exact Total.bodyShape inp.generated tag (Total.nesting site tag)
      (fun pos _ => Total.itemCoverage (site.down pos))
  have scope := EvalCoverage.bodyScope site yes
  obtain ⟨code,run,lex,vars,br,ct⟩ := compile_body (Nested.supplied s site) (.self _) inp tag yes []
    (Tail.functionRoot (hasUseStrictDirective b) b)
  refine ⟨body_labels site.cert yes,code,?_,lex,vars,br,ct,
    (FunctionDefinitionAudit.body_names lex vars).mp scope⟩
  unfold translateBody
  rw [parse.ready]
  exact run

theorem bodyPiece (ok : DynamicAccepted (sourceFeatures r opts) source p b e) :
    let cfg : Config := {annexB := r.browser,strict := hasUseStrictDirective b}
    validLabelsFor cfg b = true ∧ ∃ code, translateBody r cfg opts b = .ok (.body code) ∧
      lexicallyDeclaredNames b = .ok (code.lexical.map LexicalName.name) ∧
      varDeclaredNames b = .ok (code.variables.flatMap IR.VarDecl.names) ∧
      code.freeBreak = false ∧ code.freeContinue = false ∧ code.namesValid = true :=
  bodyPieceOf (kind := kind) ok.bodyParse ok.bodyValid

end Ecma262.Runtime.DynamicCoverage

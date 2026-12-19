module

public import Ecma262.Runtime.ArrowAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {nt : NT} {tree head params body : Node} {ps : List Parameter} {code : ScriptBody}

/-- Parameter-list uniqueness, the strict directive restriction, lexical
redeclaration and the ordinary arrow's forbidden forms of suspension.
§15.9.1 tests the async arrow's raw cover separately in Refines.asyncArrow. -/
def invalid (nt : NT) (head body : Node) (ps : List Parameter) (locals : List JSString) :=
  !decide (parameterNames ps).Nodup ||
  (hasUseStrictDirective body && !simpleParameters ps) ||
  (parameterNames ps).any locals.contains ||
  (nt == .ArrowFunction && (containsNonterminal head .YieldExpression ||
      containsNonterminal head .AwaitExpression))

theorem invalid_iff (nt : NT) (head body : Node) (ps : List Parameter) (locals : List JSString) :
    invalid nt head body ps locals = true ↔
      ¬(parameterNames ps).Nodup ∨
      (hasUseStrictDirective body ∧ simpleParameters ps = false) ∨
      (∃ x, x ∈ parameterNames ps ∧ x ∈ locals) ∨
      (nt = .ArrowFunction ∧ (containsNonterminal head .YieldExpression ∨
        containsNonterminal head .AwaitExpression)) := by
  simp [invalid,or_assoc]

theorem Shape.static_eq (shape : Shape nt tree head params body)
    (header : Header r opts cfg path head params ps)
    (locals : lexicallyDeclaredNames body = .ok names) (outer : Config) :
    SourceCode.checkFunction outer tree =
      if invalid nt head body ps names then .error .syntaxError else .ok () := by
  rw [shape.static]
  unfold SourceCode.checkParameters invalid
  rw [header.simple,header.bound,locals]
  by_cases dir : (hasUseStrictDirective body && !simpleParameters ps) = true
  · simp only [dir,Bool.or_true,Bool.true_or,ite_true]; rfl
  simp only [Bool.not_eq_true] at dir
  simp only [dir,Bool.false_eq_true,ite_false,Bool.true_or,ite_true,Bind.bind,Except.bind]
  by_cases duplicates : (parameterNames ps).Nodup
  · simp only [duplicates,decide_true,Bool.not_true,Bool.false_or]
    cases (parameterNames ps).any names.contains
    · cases (nt == .ArrowFunction) <;> cases containsNonterminal head .YieldExpression <;>
        cases containsNonterminal head .AwaitExpression <;> rfl
    · rfl
  · simp only [duplicates,decide_false,Bool.not_false,Bool.true_or]; rfl

private theorem steps_checked (cfg : Config) (path : List Nat) (nt : NT)
    (tree head params body : Node) (ps : List Parameter) (code : ScriptBody)
    (labels : validLabelsFor (inner cfg body) body) :
    steps cfg path nt tree head params body (ParameterAudit.checked true ps) (.ok (.body code)) =
      if invalid nt head body ps (code.lexical.map LexicalName.name) ||
          code.freeBreak || code.freeContinue || !code.namesValid then
        .error .syntaxError
      else .ok (.expr (arrowExpression (syntaxOf cfg path nt tree params body))) := by
  unfold steps ParameterAudit.checked invalid
  simp only [labels,ite_true,Bind.bind,Except.bind,Except.pure,pure]
  by_cases duplicates : (parameterNames ps).Nodup
  · simp only [duplicates,decide_true,Bool.not_true,Bool.false_or,Bool.true_and,Bool.false_eq_true,
      ite_false]
    by_cases dir : (hasUseStrictDirective body && !simpleParameters ps) = true
    · simp only [dir,Bool.true_or,ite_true]; rfl
    simp only [Bool.not_eq_true] at dir
    simp only [dir,Bool.false_eq_true,ite_false,Bool.false_or]
    by_cases conflict : (code.freeBreak || code.freeContinue || !code.namesValid ||
        (parameterNames ps).any (code.lexical.map LexicalName.name).contains) = true
    · have error :
        ((parameterNames ps).any (code.lexical.map LexicalName.name).contains ||
          (nt == .ArrowFunction && (containsNonterminal head .YieldExpression ||
            containsNonterminal head .AwaitExpression)) ||
          code.freeBreak || code.freeContinue || !code.namesValid) = true := by
        simp only [Bool.or_eq_true] at conflict ⊢; grind
      simp only [conflict,error,ite_true]
      rfl
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at conflict
    obtain ⟨⟨⟨br,co⟩,names⟩,fresh⟩ := conflict
    simp only [br,co,names,fresh,Bool.false_or,Bool.or_false,Bool.false_eq_true,ite_false]
    split <;> rfl
  · simp only [duplicates,decide_false,Bool.not_false,Bool.true_or]; rfl

theorem Shape.checked (shape : Shape nt tree head params body)
    (done : fullyRefined tree) (labels : validLabelsFor (inner cfg body) body)
    (header : Header r opts (inner cfg body) (0::path) head params ps)
    (translated : translateBody r (inner cfg body) opts body (1::path) = .ok (.body code)) :
    translateBody r cfg opts tree path =
      if invalid nt head body ps (code.lexical.map LexicalName.name) ||
          code.freeBreak || code.freeContinue || !code.namesValid then
        .error .syntaxError
      else .ok (.expr (arrowExpression (syntaxOf cfg path nt tree params body))) := by
  rw [shape.translate done,header.translation,translated,steps_checked _ _ _ _ _ _ _ _ _ labels]

/-- The source predicate and the actual compiler reject the same arrow
when the body itself passes its scope and control-flow checks and the
body's lexical declarations have their syntax-directed names. -/
theorem Shape.agree (shape : Shape nt tree head params body)
    (done : fullyRefined tree) (labels : validLabelsFor (inner cfg body) body)
    (header : Header r opts (inner cfg body) (0::path) head params ps)
    (translated : translateBody r (inner cfg body) opts body (1::path) = .ok (.body code))
    (locals : lexicallyDeclaredNames body = .ok (code.lexical.map LexicalName.name))
    (noBreak : code.freeBreak = false) (noContinue : code.freeContinue = false)
    (scope : code.namesValid) :
    translateBody r cfg opts tree path =
      (match SourceCode.checkFunction cfg tree with
      | .ok () => .ok (.expr (arrowExpression (syntaxOf cfg path nt tree params body)))
      | .error .syntaxError => .error .syntaxError
      | .error .stringLimit => .error .stringLimit
      | .error (.invalidTree n) => .error (.unsupported n)) := by
  rw [shape.checked done labels header translated,shape.static_eq header locals]
  simp only [noBreak,noContinue,scope,Bool.not_true,Bool.or_false]
  split <;> rfl

/-- For every completed refinement of the covered alternative,
the original cover passed both Contains queries. The unchanged and
generic production constructors cannot bypass this restriction, since
both leave a pending AsyncArrowHead request at the parent. -/
theorem async_cover_checked {cover mark : Node} {ts : Grammar.Stream} {ρ : Env}
    (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (done : FullyRefines cfg (.production .AsyncArrowFunction ts ρ [cover,mark,body]) tree) :
    containsNonterminal cover .YieldExpression = false ∧
      containsNonterminal cover .AwaitExpression = false := by
  obtain ⟨step,complete⟩ := done
  generalize eq : [cover,mark,body] = ns at step
  cases step with
  | unchanged =>
    cases eq
    have clear := ((Supplemental.complete_iff _).mp complete).1
    simp [Supplemental.request,kind] at clear
  | production kids =>
    cases eq
    cases kids with
    | cons hd tl =>
      cases tl with
      | cons _ tl =>
        cases tl with
        | cons _ tl =>
          cases tl
          rw [hd.symbol] at kind
          have clear := ((Supplemental.complete_iff _).mp complete).1
          simp [Supplemental.request,kind] at clear
  | asyncArrow _ _ valid =>
    cases eq
    simpa [validAsyncCover] using valid
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

/-- Either raw suspension blocks every possible fully refined tree,
independently of the supplemental parse, body and target configuration. -/
theorem async_suspension {cover mark : Node} {ts : Grammar.Stream} {ρ : Env}
    (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (bad : containsNonterminal cover .YieldExpression ∨
      containsNonterminal cover .AwaitExpression) :
    ¬ FullyRefines cfg (.production .AsyncArrowFunction ts ρ [cover,mark,body]) tree := by
  intro done
  obtain ⟨y,a⟩ := async_cover_checked kind done
  simp [y,a] at bad

end Ecma262.Runtime.ArrowAudit

module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Arrow.Header
public import Ecma262.Runtime.ExpressionCoverage.Directive.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : NT} {x n head params b : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

private def admissible (b : Node) : Bool :=
  match b.children with
  | [.production .ExpressionBody ..] => true
  | [_,code,_] => body code
  | _ => false

/-- Concise expressions and supported block statements. A "use strict"
directive remains in the statement list, including when it changes the
strictness of the parameter list and body. -/
def arrows : Node → Bool
  | .production .ArrowFunction _ _ [_,_,b]
  | .production .AsyncArrowFunction _ _ [_,_,b]
  | .production .AsyncArrowFunction _ _ [_,_,_,b] => admissible b
  | _ => false

namespace Arrows

theorem block_test (yes : arrows x = true)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    body (f.node (blockGoal (k == .AsyncArrowFunction))) = true := by
  cases form <;> exact yes

theorem extend (form : Shape k x head params b) (yes : ParameterOperands.arrows x = true) :
    arrows x = true := by
  cases form.bodyForm with
  | expr => cases form <;> rfl
  | block =>
    have test := old (ParameterOperands.Arrows.block_test yes form)
    cases form <;> exact test

theorem block_checks (test : body (f.node (blockGoal async)) = true) :
    let b := block async ts ρ l f u
    validLabelsFor cfg b = true ∧ checkScope b = .ok () := by
  refine FunctionBody.Series.forward (child := f.node (blockGoal async)) ?_ ?_ (checks test cfg)
  · cases async <;> rfl
  · intro check labels
    cases async <;> exact Bool.or_false _

theorem stat (checked : checkFunction ctx.cfg x = .ok ()) (yes : arrows x = true) :
    Arrow.Static ctx x := by
  refine ⟨checked,?_⟩
  intro j hd ps y form
  cases form.bodyForm with
  | expr => cases j == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
  | block => exact block_checks (block_test yes form)

theorem braces (p : Input ctx k x) (s : Supply ctx x)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (test : body (f.node (blockGoal (k == .AsyncArrowFunction))) = true) (path : List Nat) :
    ∃ code, Arrow.Block ctx (inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u))
      path (k == .AsyncArrowFunction) (f.node (blockGoal (k == .AsyncArrowFunction))) code := by
  cases directive : hasUseStrictDirective (block (k == .AsyncArrowFunction) ts ρ l f u) with
  | false =>
    have no : hasUseStrictDirective (f.node (blockGoal (k == .AsyncArrowFunction))) = false := by
      cases e : k == .AsyncArrowFunction <;> rw [e] at directive <;> exact directive
    exact FunctionBody.Braces.body p form (off test no)
      (FunctionBody.Expressions.of_smaller s.smaller (FunctionBody.Braces.position form)) path
  | true =>
    have eq : inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u) =
        (Classes.strict ctx).cfg := by simp [inner,directive,Classes.strict]
    rw [eq]
    have seen : Enters x (f.node (blockGoal (k == .AsyncArrowFunction))) := code_path form directive
    have sub : Input (Classes.strict ctx) (blockGoal (k == .AsyncArrowFunction))
        (f.node (blockGoal (k == .AsyncArrowFunction))) := input s p.valid seen rfl
    obtain ⟨_,done⟩ := compiled sub (by cases k == .AsyncArrowFunction <;> decide)
      test (FunctionBody.Expressions.of_smaller (s.inner _ seen) ⟨[],rfl⟩)
      (1::1::path) ((Classes.strict ctx).cfg.strict && !(k == .AsyncArrowFunction))
    exact ⟨_,done.translated,done.lexical,done.variables,done.freeBreak,done.freeContinue⟩

end Arrows

end Ecma262.Runtime.ExpressionCoverage.Directive

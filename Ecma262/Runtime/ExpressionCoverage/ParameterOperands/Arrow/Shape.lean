module

public import Ecma262.Runtime.ExpressionCoverage.Weak.Arrow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ParameterOperands
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {path addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

private def admissible (body : Node) : Bool :=
  match body.children with
  | [.production .ExpressionBody ..] => true
  | [_,code,_] => FunctionBody.simple code
  | _ => false

/-- This check restricts only the arrow body. Its complete parameter
list, including patterns, rest and defaults, comes from the retained
ordinary head or the supplemental async or parenthesized grammar. -/
def arrows : Node → Bool
  | .production .ArrowFunction _ _ [_,_,body]
  | .production .AsyncArrowFunction _ _ [_,_,body]
  | .production .AsyncArrowFunction _ _ [_,_,_,body] => admissible body
  | _ => false

namespace Arrows

theorem block_test (yes : arrows x = true)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    FunctionBody.simple (f.node (blockGoal (k == .AsyncArrowFunction))) = true := by
  cases form <;> exact yes

theorem extend (form : Shape k x head params body) (yes : Arrow.Returns.plain x = true) :
    arrows x = true := by
  cases form.bodyForm with
  | expr => cases form <;> rfl
  | block =>
    have test := Weak.Arrows.plain_block yes form
    cases form <;> exact test

theorem no_directive (yes : arrows x = true) (form : Shape k x head params body) :
    hasUseStrictDirective body = false := by
  cases form.bodyForm with
  | expr => cases k == .AsyncArrowFunction <;> rfl
  | block => exact FunctionBody.Braces.noDirective_block (block_test yes form)

theorem stat (checked : checkFunction ctx.cfg x = .ok ())
    (yes : arrows x = true) : Arrow.Static ctx x := by
  refine ⟨checked,?_⟩
  intro j hd ps b form
  cases form.bodyForm with
  | expr => cases j == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
  | block => exact Weak.Arrows.block_checks (block_test yes form)

/-- The compiler translates the whole head at slot zero. A covered
async arrow has an AsyncArrowHead containing the async keyword and the
refined formal list, whereas a direct async binding is the second child
of the function in the source grammar. -/
theorem head_layout (form : Shape k x head params body) :
    head ∈ x.children ∧ ∃ nt f, ParameterAudit.Layout nt f ∧ head = f.node nt := by
  cases form with
  | ordinary h _ _ _ => exact ⟨.head _,_,_,h,rfl⟩
  | direct h _ _ _ _ => exact ⟨.tail _ (.head _),_,_,h,rfl⟩
  | @covered f b w ts ρ a σ t h _ keyword _ _ =>
    exact ⟨.head _,_,_,ParameterAudit.Layout.asyncHead (ts := a) (ρ := σ) keyword h,rfl⟩

/-- There is no strict-mode directive in a supported body. In
particular the temporary flag on an async head is off at this step. -/
theorem valid_head (parent : Valid ctx x) (yes : arrows x = true)
    (form : Shape k x head params body) : Valid ctx head := by
  have flags := Bool.or_eq_false_iff.mp (form.strictMode.2.trans (no_directive yes form))
  have noMode : mode ctx.cfg.strict x = ctx.cfg.strict := by
    cases form <;> cases ctx.cfg.strict <;> rfl
  refine parent.child (head_layout form).1 ?_
  intro rest
  simp [noMode,childStrict,flags.1,flags.2]

end Arrows

end Ecma262.Runtime.ExpressionCoverage.ParameterOperands

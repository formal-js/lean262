module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteRows
-- Generating the equations of `describeSet` here needs auxiliary lemmas
-- that its module keeps private.
import all Ecma262.RegExp.Reader.Escape.Base

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

theorem sets (tag : nt = .ClassContents ∨ nt = .ClassSetExpression ∨ nt = .ClassUnion ∨
       nt = .ClassIntersection ∨ nt = .ClassSubtraction ∨ nt = .ClassSetOperand ∨
       nt = .NestedClass ∨ nt = .ClassStringDisjunction ∨ nt = .ClassStringDisjunctionContents)
    (mem : r ∈ productions {} nt) (cs : ClassRow r.rhs xs ys) :
    Same nt (.production nt ts ρ xs) (.production nt us ρ ys) := by
  have safe := cs.safe
  have may := cs.may
  rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | change _ ∈ rulesClassContents at mem
    | change _ ∈ rulesClassSetExpression at mem
    | change _ ∈ rulesClassUnion at mem
    | change _ ∈ rulesClassIntersection at mem
    | change _ ∈ rulesClassSubtraction at mem
    | change _ ∈ rulesClassSetOperand at mem
    | change _ ∈ rulesNestedClass at mem
    | change _ ∈ rulesClassStringDisjunction at mem
    | change _ ∈ rulesClassStringDisjunctionContents at mem
  all_goals
    simp only [rulesClassContents,rulesClassSetExpression,rulesClassUnion,rulesClassIntersection,
      rulesClassSubtraction,rulesClassSetOperand,rulesNestedClass,rulesClassStringDisjunction,
      rulesClassStringDisjunctionContents,List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals
    cases cs <;> repeat' (rename_i tail; change ClassRow _ _ _ at tail; cases tail)
  all_goals
    refine ⟨.node (by decide) safe rfl ?_,?_,?_⟩
    · intros
      first | rfl | (have h := (‹Same .ClassContents _ _›).may; simp only [validPatternNode,h])
    · unfold mayContainStrings at may ⊢
      conv => lhs; rw [folded]
      conv => rhs; rw [folded]
      simp only [Node.children,may]
    simp only [Observed,ShapeEq]
    conv => lhs; rw [describeSet]
    conv => rhs; rw [describeSet]


  all_goals
    clear safe may
    try rfl
  all_goals
    first
    | (rename_i i _ _ _ _ _ h; have a := i.obs; have b := h.obs;
       simp only [Observed,ShapeEq] at a b; simp only [a,b])
    | (rename_i i _ _ _ _ _ _ h; have a := i.obs; have b := h.obs;
       simp only [Observed,ShapeEq] at a b; simp only [a,b])
    | (rename_i h _; have a := h.obs; simp only [Observed,ShapeEq] at a; simp only [a])
    | (rename_i h; have a := h.obs; simp only [Observed,ShapeEq] at a;
       first | (have p := a.1.shape.eq; simp only [p,Node.symbol]) | simp only [a,Node.symbol])
end Ecma262.RegExp.Reader.ClassRewrite

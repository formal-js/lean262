module

public import Ecma262.Runtime.ExpressionCoverage.TemplateOrder

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Templates
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (childrenAt children_cons children_nil)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : NT} {x y n : Node} {xs : List Node}
    {ts : Stream} {ρ : Env} {t : Token} {path : List Nat} {tail : Bool}
    {ev : IR.Exp} {subs : List IR.Exp} {parts : List Piece} {i : Nat}

theorem no_tail (level : k ∈ levels) (xs : List Node) (i : Nat) :
    Tail.child k xs i = false := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl <;> simp [Tail.child] <;> split <;> rfl

theorem inputs (level : k ∈ levels)
    (ps : childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok parts) :
    pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok parts := by
  have noIf : (k == .IfStatement) = false := by
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
    rcases level with rfl|rfl|rfl|rfl <;> rfl
  simp only [pieces,no_tail level,Bool.and_false,noIf,Bool.false_eq_true,ite_false]
  exact ps

def value (n : Node) (subs : List IR.Exp) : Syntax.Expr := {code := .template n subs}

def output (n : Node) (path : List Nat) (subs : List IR.Exp) : Piece :=
  match n with
  | .production .TemplateLiteral _ ρ _ =>
    if ρ .Tagged then .template path n subs else .expr (value n subs)
  | _ => .substitutions subs

theorem top (ok : validTemplate (.production .TemplateLiteral ts ρ xs) = true)
    (ps : childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok [.substitutions subs]) :
    compile ctx.realm ctx.opts (.production .TemplateLiteral ts ρ xs) path ctx.cfg tail =
      .ok (output (.production .TemplateLiteral ts ρ xs) path subs) := by
  have seq := inputs (ctx := ctx) (tail := tail) (k := .TemplateLiteral) (by decide) ps
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
    rw [seq]
  change (do
      unless validTemplate (.production .TemplateLiteral ts ρ xs) do throw .syntaxError
      if ρ .Tagged then return .template path (.production .TemplateLiteral ts ρ xs) subs
      return .expr (value (.production .TemplateLiteral ts ρ xs) subs) : Syntax.Translation Piece) = _
  simp only [ok,output,ite_true]
  split <;> rfl

def collect (k : NT) (parts : List Piece) : Syntax.Translation Piece := do
  return .substitutions (← parts.mapM fun item => match item with
    | .substitutions es => pure es
    | .expr e => pure [e.code]
    | _ => throw (.unsupported (some k))).flatten

theorem inner (level : k ∈ [NT.SubstitutionTemplate,.TemplateSpans,.TemplateMiddleList])
    (ps : childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok parts) :
    compile ctx.realm ctx.opts (.production k ts ρ xs) path ctx.cfg tail = collect k parts := by
  have seq := inputs (ctx := ctx) (tail := tail) (k := k) (List.mem_cons_of_mem _ level) ps
  simp only [List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
      rw [seq]
    rfl

theorem Tree.inner_output (h : Tree ctx k n) (ne : k ≠ .TemplateLiteral) :
    output n path subs = .substitutions subs := by
  cases h <;> first | contradiction | rfl

theorem Tree.translated (h : Tree ctx k n) (path : List Nat) (tail : Bool) :
    ∃ subs, compile ctx.realm ctx.opts n path ctx.cfg tail = .ok (output n path subs) ∧
      Aligned ctx n path (templateExpressions n) subs := by
  induction h generalizing path tail with
  | one ok =>
    exact ⟨[],top ok (children_cons rfl children_nil),.nil⟩
  | wrapped ok sub ih =>
    obtain ⟨subs,done,aligned⟩ := ih (0::path) false
    rw [sub.inner_output (by decide)] at done
    refine ⟨subs,top ok (children_cons done children_nil),?_⟩
    simp only [expressions (k := .TemplateLiteral) (by decide),List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    exact aligned.lift rfl
  | head typed rest ih =>
    obtain ⟨e,first,md⟩ := typed (1::path) false
    obtain ⟨subs,done,aligned⟩ := ih (2::path) false
    rw [rest.inner_output (by decide)] at done
    refine ⟨e.code::subs,?_,?_⟩
    · rw [inner (by decide) (children_cons (piece := .substitutions []) rfl
        (children_cons first (children_cons done children_nil)))]
      change Except.ok (Piece.substitutions (e.code::(subs ++ []))) = _
      rw [List.append_nil]
      rfl
    · simp (disch := decide) only [expressions,expression_leaf,token_bare,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.nil_append,List.cons_append]
      exact .cons (.direct rfl first md) (aligned.lift rfl)
  | last =>
    refine ⟨[],?_,.nil⟩
    rw [inner (by decide) (children_cons (piece := .substitutions []) rfl children_nil)]
    rfl
  | spans m ih =>
    obtain ⟨subs,done,aligned⟩ := ih (0::path) false
    rw [m.inner_output (by decide)] at done
    refine ⟨subs,?_,?_⟩
    · rw [inner (by decide) (children_cons done
        (children_cons (piece := .substitutions []) rfl children_nil))]
      change Except.ok (Piece.substitutions (subs ++ [])) = _
      rw [List.append_nil]
      rfl
    · simp (disch := decide) only [expressions,token_bare,List.flatMap_cons,List.flatMap_nil,
        List.append_nil]
      exact aligned.lift rfl
  | middle typed =>
    obtain ⟨e,done,md⟩ := typed (1::path) false
    refine ⟨[e.code],?_,.cons (.direct rfl done md) .nil⟩
    rw [inner (by decide) (children_cons (piece := .substitutions []) rfl
      (children_cons done children_nil))]
    rfl
  | more m typed ih =>
    obtain ⟨e,last,md⟩ := typed (2::path) false
    obtain ⟨subs,done,aligned⟩ := ih (0::path) false
    rw [m.inner_output (by decide)] at done
    refine ⟨subs ++ [e.code],?_,?_⟩
    · rw [inner (by decide) (children_cons done
        (children_cons (piece := .substitutions []) rfl (children_cons last children_nil)))]
      rfl
    · simp (disch := decide) only [expressions,expression_leaf,token_bare,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.nil_append]
      exact (aligned.lift rfl).snoc (.direct rfl last md)

end Ecma262.Runtime.ExpressionCoverage.Templates

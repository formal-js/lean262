module

public import Ecma262.Runtime.SourceAgreement.Localization.Assignment

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar Supplemental

theorem terminal_eq (h : Refines c x y) (word : List Nat) :
    terminal y word = terminal x word := by
  simp only [terminal,Node.text,←h.span,←h.symbol]

private theorem target (before : RefinesChildren c bs bt) (after : RefinesChildren c xs ys)
    (ok : forTarget bs xs = true) : forTarget bt ys = true := by
  unfold forTarget at ok
  split at ok
  · cases before with | cons f before =>
    cases before with | cons lp before =>
    cases before
    cases after with | cons op after =>
    cases after with | cons rhs after =>
    cases after with | cons rp after =>
    cases after with | cons stmt after =>
    cases after
    simpa only [forTarget,terminal_eq f,terminal_eq lp,terminal_eq op,terminal_eq rp,
      ←rhs.symbol,←stmt.symbol] using ok
  · cases before with | cons f before =>
    cases before with | cons aw before =>
    cases before with | cons lp before =>
    cases before
    cases after with | cons op after =>
    cases after with | cons rhs after =>
    cases after with | cons rp after =>
    cases after with | cons stmt after =>
    cases after
    simpa only [forTarget,terminal_eq f,terminal_eq aw,terminal_eq lp,terminal_eq op,terminal_eq rp,
      ←rhs.symbol,←stmt.symbol] using ok
  · contradiction

private theorem context (before : RefinesChildren c bs bt) (child : Refines c x y)
    (after : RefinesChildren c xs ys)
    (ok : assignmentContext nt bs x xs = true) : assignmentContext nt bt y ys = true := by
  unfold assignmentContext at ok ⊢
  obtain ⟨front,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · rw [←child.symbol]
    obtain ⟨kind,good⟩ := Bool.and_eq_true_iff.mp front
    exact Bool.and_eq_true_iff.mpr ⟨kind,lhsPreserved child (beq_iff_eq.mp kind) good⟩
  split at rest
  · cases before
    cases after with | cons op after =>
    cases after with | cons rhs after =>
    cases after
    simpa only [terminal_eq op,←rhs.symbol] using rest
  · exact target before after rest
  · cases before;cases after;rfl
  · contradiction

/-- An ordinary refinement of the children cannot silently discharge a
supplemental request issued by their parent. -/
theorem no_request (h : RefinesChildren c xs ys)
    (none : request (.production nt ts env ys) = Option.none) :
    request (.production nt ts env xs) = Option.none := by
  unfold request
  split
  all_goals try rfl
  all_goals
    rename_i eq
    rw [Node.production.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,rfl,h1,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
  all_goals try
    cases h
    simpa only [request,←h1.symbol,ite_eq_right_iff,reduceCtorEq] using none
  all_goals try
    obtain ⟨_,_,rfl,h2,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h3,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    cases h
    simpa only [request,←h1.symbol,ite_eq_right_iff,reduceCtorEq] using none

  case h_7 =>
    simp only [request,assignmentRequest,ite_eq_right_iff,reduceCtorEq,imp_false] at none ⊢
    exact fun ok => none (context .nil h1 h ok)
  case h_8 =>
    cases h
    simp only [request,assignmentRequest,ite_eq_right_iff,reduceCtorEq,imp_false] at none ⊢
    exact fun ok => none (context .nil h1 .nil ok)
  all_goals
    obtain ⟨_,_,rfl,h2,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h3,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h4,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h5,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h6,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    obtain ⟨_,_,rfl,h7,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
  case h_9 =>
    cases h
    simp only [request,assignmentRequest,ite_eq_right_iff,reduceCtorEq,imp_false] at none ⊢
    exact fun ok => none (context (.cons h1 (.cons h2 .nil)) h3
      (.cons h4 (.cons h5 (.cons h6 (.cons h7 .nil)))) ok)
  case h_10 =>
    obtain ⟨_,_,rfl,h8,h⟩ := Ecma262.Grammar.RefinesChildren.cons_inv h
    cases h
    simp only [request,assignmentRequest,ite_eq_right_iff,reduceCtorEq,imp_false] at none ⊢
    exact fun ok => none (context (.cons h1 (.cons h2 (.cons h3 .nil))) h4
      (.cons h5 (.cons h6 (.cons h7 (.cons h8 .nil)))) ok)

theorem assignment_request (ok : assignmentContext nt before x after = true) :
    request (.production nt ts e (before ++ x :: after)) =
      some ⟨before.length,x,.AssignmentPattern,arrowArgs e⟩ := by
  have m := (Bool.and_eq_true_iff.mp ok).2
  split at m
  · simp only [request,assignmentRequest,List.nil_append,ok,ite_true]
  · unfold forTarget at m
    split at m <;> first | contradiction | simp only [List.cons_append,List.nil_append,request,assignmentRequest,ok,ite_true]
  · simp only [request,assignmentRequest,List.nil_append,ok,ite_true]
  · contradiction

end Ecma262.Runtime.SourceAgreement.Localization

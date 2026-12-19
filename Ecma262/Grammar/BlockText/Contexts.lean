module

public import Ecma262.Grammar.ASI.TemplateContext
public import Ecma262.Grammar.BlockText.Marks
public import Ecma262.Grammar.Chart.GoalSelection
public import Ecma262.Grammar.Chart.Prefix.Total

@[expose] public section

namespace Ecma262.Grammar.BlockText
open ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev exteriorNT := TemplateContext.exteriorNT

def Clean (ts : Stream) := ∀ t ∈ ts, ∃ p, t.text = [p] ∧ Mark p

theorem clean_append (h : Clean (xs ++ ys)) : Clean xs ∧ Clean ys :=
  ⟨fun t m => h t (List.mem_append_left _ m),fun t m => h t (List.mem_append_right _ m)⟩

theorem clean_cons (h : Clean xs) (head : ∃ p, t.text = [p] ∧ Mark p) : Clean (xs ++ [t]) := by
  intro u m
  rcases List.mem_append.mp m with m | m
  · exact h _ m
  · obtain rfl := List.mem_singleton.mp m
    exact head

theorem no_continuation (c : Config) (out : exteriorNT goal) (clean : Clean before) :
    ¬(permits c goal [] before .TemplateMiddle ∨ permits c goal [] before .TemplateTail) := by
  apply TemplateContext.no_continuation out
  apply List.all_eq_true.mpr
  intro t mem
  obtain ⟨p,spell,mark⟩ := clean t mem
  rw [spell]
  rcases mark with rfl|rfl|rfl <;> rfl

/-- The regular-expression bit is chosen by the total grammar query.
The subsequent maximality proof works for either result. -/
theorem context (c : Config) (syn : LexicalAudit.syntactic goal = true)
    (out : exteriorNT goal) (clean : Clean before) (first : Bool) :
    ∃ r, lexicalContext c goal [] before first r false := by
  have no := no_continuation c out clean
  have answer := Chart.unexceptional (Chart.GoalSelection.permitted (c := c)
    (args := []) (before := before) syn (fun t test => Chart.totalAsk c goal [] before t [] none test)
    .RegularExpressionLiteral (.inl rfl))
  cases answer with
  | isTrue perm => exact ⟨true,.inr ⟨iff_of_true rfl perm,iff_of_false (by decide) no⟩⟩
  | isFalse perm => exact ⟨false,.inr ⟨iff_of_false (by decide) perm,iff_of_false (by decide) no⟩⟩

theorem lexed (c : Config) (syn : LexicalAudit.syntactic goal = true)
    (out : exteriorNT goal) (clean : Clean before) (first : Bool)
    (marks : ∀ p ∈ src, Mark p) (initial : first = true → src.head? ≠ some 125) :
    ∃ gs, Lexed c goal [] before first [] gs src (input src) (List.replicate src.length false) := by
  induction src generalizing first before with
  | nil => exact ⟨[],.eof (.inl rfl)⟩
  | cons p xs ih =>
    have m := marks p (.head _)
    obtain ⟨r,ctx⟩ := context c syn out clean first
    obtain ⟨gs,next⟩ := ih (clean_cons (t := ⟨[p],false,[]⟩) clean ⟨p,rfl,m⟩)
      false (fun x mem => marks x (.tail _ mem)) (by simp)
    rw [List.length_cons,List.replicate_succ]
    exact ⟨(r,false)::gs,.emit (inserted := false) ctx (by simp)
      (longest c xs first r m (fun h eq => initial h (congrArg some eq))) (notTrivia m) next⟩

theorem copied (c : Config) (goal : NT) (before : Stream) (src : Source)
    (rs : List SemicolonRole) (count : rs.length = src.length) :
    Steps c goal [] before (input src) (input src) (List.replicate src.length false) rs := by
  induction src generalizing before rs with
  | nil =>
    cases rs
    · exact .finish
    · contradiction
  | cons p xs ih =>
    cases rs with
    | nil => contradiction
    | cons role rest =>
      rw [List.length_cons,List.replicate_succ]
      exact .copy (fun h => Bool.noConfusion h.1) (ih _ _ (Nat.succ.inj count))

end Ecma262.Grammar.BlockText

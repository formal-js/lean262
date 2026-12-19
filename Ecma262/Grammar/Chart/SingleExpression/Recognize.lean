module

public import Ecma262.Grammar.Chart.SingleExpression.Longest
public import Ecma262.Grammar.Chart.SingleExpression.Lexer
public import Ecma262.Grammar.Chart.SingleExpression.Literal
public import Ecma262.Grammar.Chart.SingleExpression.Trivia
public import Ecma262.Grammar.Chart.Slash

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression
open ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {c : Config} {args : List Argument} {src xs tail rest : Source} {first : Bool}
    {before ts toks : Stream} {mask : List Bool}

private theorem context (p : Parse c .RegularExpressionLiteral [] (input (47 :: tail)))
    (ctx : lexicalContext c .Script args [] first r t) :
    RegexpGoal (chooseGoal first r t) := by
  rcases ctx with eq|⟨re,_⟩
  · subst first; exact .inl rfl
  have permit : permits c .Script args [] .RegularExpressionLiteral := by
    apply Slash.permitted rfl (before := []) (t := token tail []) (after := [semi]) (script args p)
    obtain ⟨body,flags,h⟩ := LexicalDeterminism.literal_total (token tail []) p
    obtain ⟨eq,pos,_⟩ := (LexicalDeterminism.literal_iff _ _ _ _).mp h
    rw [eq]
    cases body with
    | nil => contradiction
    | cons => simp [Slash.literal]
  have := re.mpr permit
  subst r
  cases first <;> cases t <;> simp [RegexpGoal,chooseGoal]

theorem emit (leading : Skipped c true src) (eq : leading.rest = 47::xs)
    (lit : Lexer.Segment c xs)
    (more : ∃ gs, Lexed c .Script args [token lit.chunk leading.leading] false [] gs lit.rest ts mask) :
    ∃ gs, Lexed c .Script args [] true [] gs src (token lit.chunk leading.leading :: ts)
      (false :: mask) := by
  apply leading.close
  rw [eq]
  obtain ⟨_,_,ctx⟩ := StableGoal.context c .Script args [] leading.initial
  obtain ⟨step,keep⟩ := maximal (context lit.parse ctx) lit.lexical
    (part := lit.chunk) (congrArg (List.cons 47) lit.split) lit.boundary
  obtain ⟨_,next⟩ := more
  exact ⟨_,.emit (inserted := false) ctx (by simp) step keep next⟩

open TokenAudit.FastPunctuation in
private theorem semi_longest (g : Goal) (tail : Source) :
    Longest c g (59 :: tail) [59] tail ∧ ¬trivia c (59 :: tail) tail := by
  have guard : Safe g 59 tail := safe (by decide) rfl
  have eq : best (59 :: tail) (bucket 59) = 1 := by
    rw [show bucket 59 = [[59]] from by decide]
    rfl
  have step := TokenAudit.FastPunctuation.longest (c := c) guard (fun h => by cases h.1) (by rw [eq]; decide)
  rw [eq] at step
  exact ⟨step,keep guard⟩

theorem eof (endOfText : Skipped c first rest) (eq : endOfText.rest = [])
    (optional : mask = [] ∨ mask = [true]) :
    ∃ gs, Lexed c .Script args before first [] gs rest [] mask := by
  apply endOfText.close
  rw [eq]
  exact ⟨[],.eof optional⟩

theorem written (gap : Skipped c false rest) (eq : gap.rest = 59 :: tail)
    (last : Skipped c false tail) (endEq : last.rest = []) :
    ∃ gs, Lexed c .Script args before false [] gs rest [semicolon gap.leading] [false] := by
  apply gap.close
  rw [eq]
  obtain ⟨r,t,ctx⟩ := StableGoal.context c .Script args before gap.initial
  obtain ⟨step,keep⟩ := semi_longest (c := c) (chooseGoal gap.initial r t) tail
  obtain ⟨_,next⟩ := eof (args := args) (before := before ++ [semicolon gap.leading])
    last endEq (.inl rfl)
  exact ⟨_,.emit (inserted := false) (marks := []) ctx (by simp) step keep next⟩

/-- Context bits are entirely erased. Supplemental parsing and restoration
of the exact written spans are identical to the ordinary frontend. -/
private def finish (p : Parse c .Script args ts)
    (lex : ∃ gs, Lexed c .Script args [] true [] gs src toks mask)
    (steps : Steps c .Script args [] toks ts mask (roles .other p)) (fuel : Nat) :
    Option (Reading c .Script args src) := do
  let ⟨tree,checked⟩ ← (refineTree c (root p) fuel).toOption
  return ⟨restoreSpans mask tree,by
    obtain ⟨_,scan⟩ := lex
    exact .parsed scan p steps checked⟩

def recognized (args : List Argument) (leading : Skipped c true src) (eq : leading.rest = 47::xs)
    (lit : Lexer.Segment c xs) (fuel : Nat) : Option (Reading c .Script args src) :=
  let gap := skip c false lit.rest
  match endGap : gap.rest with
  | [] => finish (parseWith args leading.leading [] lit.parse)
      (emit leading eq lit (eof gap endGap (.inr rfl))) (inserted args leading.leading lit.parse) fuel
  | p :: tail =>
    if yes : p = 59 then
      let last := skip c false tail
      if endEq : last.rest = [] then
        finish (parseWith args leading.leading gap.leading lit.parse)
          (emit leading eq lit (written gap (by rw [endGap,yes]) last endEq))
          (explicit args leading.leading gap.leading lit.parse) fuel
      else none
    else none

end Ecma262.Grammar.Chart.SingleExpression

module

public import Ecma262.Grammar.Chart.StableGoal
public import Ecma262.Grammar.TokenAudit.FastIdentifier.Names
public import Ecma262.Grammar.TokenAudit.FastPunctuation.Search

@[expose] public section

namespace Ecma262.Grammar.FunctionEarlyAudit
open ASI TokenAudit
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

/- A sufficient, decidable certificate for a stream of identifiers and
punctuators without inter-token trivia. Both possible non-template goals
are tested. Actual context selection remains the ASI lexical relation. -/
namespace Scanner
open FastPunctuation

def endWord : Source → Bool
  | [] => true
  | p :: _ => p != 92 && !identifierCharAllowed false p

theorem boundary (ok : endWord src = true) : RawName.Boundary src := by
  cases src <;> simp_all [endWord,RawName.Boundary]

def mark (g : Goal) (p : CodePoint) (cs rest : Source) : Bool :=
  heads.contains p.val && clean g p (cs ++ rest) && p != 63 &&
  best (p :: (cs ++ rest)) (bucket p) == cs.length + 1

def one (g : Goal) (t : Token) (rest : Source) : Bool :=
  match t.text with
  | [] => false
  | p :: cs =>
    (identifierCharAllowed true p && cs.all (identifierCharAllowed false) && endWord rest) ||
      mark g p cs rest

theorem marked (ok : mark g p cs rest = true) :
    Longest {} g ((p::cs) ++ rest) (p::cs) rest ∧ ¬trivia {} ((p::cs) ++ rest) rest := by
  simp only [mark,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨first,safe⟩,plain⟩,bestEq⟩ := ok
  have guard := FastPunctuation.safe first safe
  refine ⟨?_,FastPunctuation.keep guard⟩
  have longest := FastPunctuation.longest (c := {}) guard
    (fun h => plain h.1) (by omega)
  rw [bestEq] at longest
  change Longest {} g ((p::cs) ++ rest) (((p::cs) ++ rest).take (p::cs).length)
    (((p::cs) ++ rest).drop (p::cs).length) at longest
  rw [List.take_left,List.drop_left] at longest
  exact longest

theorem item (ok : one g t rest = true) :
    Longest {} g (t.text ++ rest) t.text rest ∧ ¬trivia {} (t.text ++ rest) rest := by
  unfold one at ok
  split at ok
  · contradiction
  · rename_i p cs eq
    rw [eq]
    rcases Bool.or_eq_true_iff.mp ok with word|sym
    · simp only [Bool.and_eq_true,List.all_eq_true] at word
      exact ⟨RawName.longest word.1.1 word.1.2 (boundary word.2),RawName.keep word.1.1⟩
    · exact marked sym

def check (first : Bool) : Stream → Bool
  | [] => true
  | t :: ts =>
    t.leading.isEmpty && !t.lineBefore && t.text.head? != some 96 &&
    one (chooseGoal first true false) t (rawTokens ts) &&
    one (chooseGoal first false false) t (rawTokens ts) &&
    check false ts

theorem scan {first : Bool} (ok : check first ts = true) (prior : TemplateContext.clean before = true) :
    ∃ gs, Lexed {} .Script [] before first [] gs (rawTokens ts) ts
      (List.replicate ts.length false) := by
  induction ts generalizing before first with
  | nil => exact ⟨[],.eof (.inl rfl)⟩
  | cons t ts ih =>
    simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨⟨leading,noLine⟩,tick⟩,yes⟩,no⟩,more⟩ := ok
    have later : TemplateContext.clean (before ++ [t]) := by
      simpa only [TemplateContext.clean,List.all_append,List.all_cons,List.all_nil,
        Bool.and_true,Bool.and_eq_true] using And.intro prior tick
    obtain ⟨gs,next⟩ := ih more later
    have tail := TemplateContext.no_continuation (c := {}) (goal := .Script)
      (args := []) rfl prior
    have context : ∃ r, lexicalContext {} .Script [] before first r false := by
      by_cases perm : permits {} .Script [] before .RegularExpressionLiteral
      · exact ⟨true,.inr ⟨iff_of_true rfl perm,iff_of_false (by decide) tail⟩⟩
      · exact ⟨false,.inr ⟨iff_of_false (by decide) perm,iff_of_false (by decide) tail⟩⟩
    obtain ⟨r,ctx⟩ := context
    have good : one (chooseGoal first r false) t (rawTokens ts) = true := by
      cases r <;> assumption
    obtain ⟨step,keep⟩ := item good
    obtain ⟨text,line,lead⟩ := t
    change lead = [] at leading
    change line = false at noLine
    subst line lead
    exact ⟨_,.emit (inserted := false) ctx (by intro e; cases e) step keep next⟩

end Scanner
end Ecma262.Grammar.FunctionEarlyAudit

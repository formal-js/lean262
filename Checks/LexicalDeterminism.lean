import Checks.ASIExamples
import Ecma262.Runtime.SourceAgreement

namespace Checks.LexicalDeterminism
open Ecma262 Grammar Grammar.ASI Grammar.LexicalDeterminism Runtime.SourceAgreement
open Checks.ASIExamples
open Grammar.ASI.Examples.Debugger (keyword)

set_option maxRecDepth 8192

theorem quotient (h : Text {} .Script [] [97,10,47,114,47,103] tree) :
    tree.span = [a,nlSlash,r,slash,g] := by
  rw [text_span rfl h ASIExamples.Source.quotientSource.text]
  rfl

theorem insertion (h : Text {} .Script [] (keyword.text ++ [10,47,114,47,103]) tree) :
    tree.span = [keyword,ASIExamples.Source.regex] := by
  rw [text_span rfl h ASIExamples.Source.regexSource.text]
  rfl

theorem increment (h : Text {} .Script [] [97,61,98,10,43,43,99] tree) :
    tree.span = [a,assign,b,nlInc,c] := by
  rw [text_span rfl h ASIExamples.Source.incrementSource.text]
  rfl

open ASIExamples.Blocks in
theorem block (h : Text {} .Script [] [123,32,49,10,50,32,125,32,51,10] tree) :
    tree.span = [lb,one,two,rb,three] := by
  rw [text_span rfl h accepted.text]
  rfl

/-- Slash tokens in `a LF /r/g` cannot be misinterpreted by any
supplemental parse, even before all cover obligations are discharged. -/
theorem quotient_literals (h : Text {} .Script [] [97,10,47,114,47,103] tree)
    (body flags : Grammar.Source) : ¬Observed tree body flags := by
  rw [observed_iff rfl h,quotient h]
  rintro ⟨t,m,spell⟩
  have size : 2 ≤ t.text.length := by rw [spell.1]; simp; omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem inserted_literal (h : Text {} .Script [] (keyword.text ++ [10,47,114,47,103]) tree) :
    Observed tree [114] [103] := by
  rw [observed_iff rfl h,insertion h]
  exact ⟨_,.tail _ (.head _),rfl,by decide,by decide⟩

private theorem tailScan (scan : Scan cfg first pending gs src ts) (eq : ts = t :: xs) :
    ∃ rest goals, pending ++ src = t.leading ++ t.text ++ rest ∧ Scan cfg false [] goals rest xs := by
  induction scan with
  | endOfInput => contradiction
  | emit step _ next =>
    cases eq
    exact ⟨_,_,by rw [step.parts,List.append_assoc],next⟩
  | discard step _ _ ih =>
    obtain ⟨rest,goals,h,s⟩ := ih eq
    exact ⟨rest,goals,by rw [step.parts,←List.append_assoc,h],s⟩

private theorem quotientTail :
    ∃ gs, Scan {} false [] gs [10,47,114,47,103] [nlSlash,r,slash,g] := by
  have h := ASIExamples.Source.quotientSource.text
  have span := quotient h
  generalize eq : restoreSpans _ _ = tree at h span
  cases h with
  | parsed lex p steps ref =>
    rw [restored_root p steps ref] at span
    obtain ⟨rest,goals,eq,s⟩ := tailScan lex.scan span
    have tail : rest = [10,47,114,47,103] := (List.cons.inj eq).2.symm
    exact ⟨goals,tail ▸ s⟩

/-- Different lexical goals really do produce distinct maximal-munch
boundaries on this exact suffix. The complete syntactic context resolves
the choice, and the generated second-token tests agree either way. -/
theorem suffix :
    Split [10,47,114,47,103] [nlSlash,r,slash,g] [ASIExamples.Source.regex] ∧
    ∀ t, Stable t [nlSlash,r,slash,g] [ASIExamples.Source.regex] := by
  obtain ⟨_,left⟩ := quotientTail
  obtain ⟨_,right⟩ := ASIExamples.Source.switched
  exact ⟨(scan_split left right.scan).resolve_left (by intro h; cases h),
    scan_observations left right.scan⟩

private theorem initial_token (scan : Scan cfg first pending gs src ts) (eq : ts = t :: xs)
    (blank : t.leading = []) : pending = [] ∧
      ∃ re tail rest, Longest cfg (chooseGoal first re tail) src t.text rest ∧ ¬trivia cfg src rest := by
  induction scan with
  | endOfInput => contradiction
  | @emit _ r m _ _ _ _ _ _ step keep _ =>
    cases eq
    exact ⟨blank,r,m,_,step,keep⟩
  | discard step _ _ ih =>
    exact False.elim (step.nonempty (List.append_eq_nil_iff.mp (ih eq).1).2)

/-- Both insertions are forced. This quantifies over the possible
lexical contexts, parse derivations, and semicolon roles simultaneously. -/
theorem forced_mask (lex : Lexed {} .Script [] [] true [] gs
    (keyword.text ++ [10,47,114,47,103]) xs ms) (p : Parse {} .Script [] us)
    (steps : Steps {} .Script [] [] xs us ms (roles .other p)) :
    xs = [keyword,ASIExamples.Source.regex] ∧ ms = [false,true,false,true] ∧
      us = [keyword,semi,ASIExamples.Source.regex,semi] := by
  have h : xs = [keyword,ASIExamples.Source.regex] := by
    have text : Text {} .Script [] (keyword.text ++ [10,47,114,47,103])
        (restoreSpans ms (root p)) := .parsed lex p steps .unchanged
    exact (restored_root p steps Refines.unchanged).symm.trans (insertion text)
  obtain ⟨_,_,_,rest,start,keep⟩ := initial_token lex.scan h rfl
  have eq := List.append_cancel_left start.parts
  subst rest
  obtain ⟨goals,more⟩ := ASIExamples.Source.switched
  have expected : Lexed {} .Script [] [] true [] ((false,false) :: goals)
      (keyword.text ++ [10,47,114,47,103]) [keyword,ASIExamples.Source.regex] [false,true,false,true] :=
    .emit (inserted := false) (marks := [true,false,true]) (.inl rfl)
      (by simp) start keep more
  exact (unique_streams rfl lex expected p ASIExamples.Source.regexScript steps
    ASIExamples.Source.regexSteps).2.2

def classLiteral : Parse {} .RegularExpressionLiteral [] (input [47,91,47,93,47,105]) := by
  refine Derivation.call (part := input [47,91,47,93,47,105]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine .chars (ps := [47]) (ts := input [91,47,93,47,105]) rfl ?_
  refine .call (part := input [91,47,93]) (ts := input [47,105])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl ?_
  · refine .call (part := input [91,47,93]) (ts := input [47,105])
      (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl ?_
    · refine .call (part := input [91,47,93]) (ts := input [47,105])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
      refine .chars (ps := [91]) (ts := input [47,93,47,105]) rfl ?_
      refine .call (part := input [47]) (ts := input [93,47,105])
        (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl
        (.chars (ps := [93]) (ts := input [47,105]) rfl .done)
      refine .call (part := []) (ts := input [47,93,47,105])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_
      iterate 2
        refine .call (part := input [47]) (ts := input [93,47,105]) (r := ⟨[],_,.exclude _⟩) (.head _) (by simp) ?_ rfl .done
      exact .call (part := input [47]) (ts := input [93,47,105])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char rfl .done) rfl .done
    · exact .call (part := []) (ts := input [47,105])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl .done
  · refine .chars (ps := [47]) (ts := input [105]) rfl ?_
    refine .call (part := input [105]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine .call (part := []) (ts := input [105]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl ?_
    iterate 2
      refine .call (part := input [105]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .char rfl .done

/-- Even though a slash appears inside the class, the flag boundary
can only be the final slash. -/
theorem slash_in_class :
    RegExp.literalText (.token .RegularExpressionLiteral ⟨[47,91,47,93,47,105],false,[]⟩ classLiteral.forest) =
      some ([91,47,93],[105]) := by
  apply (literal_iff ⟨[47,91,47,93,47,105],false,[]⟩ classLiteral _ _).mpr
  exact ⟨rfl,by decide,by decide⟩

end Checks.LexicalDeterminism

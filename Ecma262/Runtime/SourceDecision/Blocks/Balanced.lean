module

public import Ecma262.Runtime.SourceDecision.Blocks
public import Ecma262.Grammar.BlockText

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI SourceCode SourceAgreement.Blocks
open BlockText (Balanced Mark)

variable {src xs ys zs : Source} {entry : Entry} {f : Features} {n : Node}

theorem within_marks (only : ∀ p ∈ src, Mark p) : Within src := by
  intro p mem
  rcases only p mem with rfl|rfl|rfl <;> decide

/- Retain the distinction between actual and virtual punctuation.
The only code point that may be absent from the original stream is
one that an insertion step contributed. -/
private inductive Drops : Source → Source → Prop
  | nil : Drops [] []
  | keep {p : CodePoint} {xs ys : Source} (next : Drops xs ys) : Drops (p :: xs) (p :: ys)
  | semi {xs ys : Source} (next : Drops xs ys) : Drops (59 :: xs) ys

private theorem Drops.copy (pre : Source) (h : Drops xs ys) : Drops (pre ++ xs) (pre ++ ys) := by
  induction pre with
  | nil => exact h
  | cons p ps ih => exact .keep ih

private theorem Drops.divide (h : Drops (xs ++ ys) zs) :
    ∃ us vs, zs = us ++ vs ∧ Drops xs us ∧ Drops ys vs := by
  induction xs generalizing zs with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | keep next =>
      obtain ⟨us,vs,rfl,a,b⟩ := ih next
      exact ⟨x :: us,vs,rfl,.keep a,b⟩
    | semi next =>
      obtain ⟨us,vs,rfl,a,b⟩ := ih next
      exact ⟨us,vs,rfl,.semi a,b⟩

private theorem Drops.preserves (h : Balanced xs) (d : Drops xs ys) : Balanced ys := by
  induction h generalizing ys with
  | nil => cases d; exact .nil
  | semi _ prev =>
    obtain ⟨us,vs,rfl,a,b⟩ := d.divide
    cases b with
    | keep last => cases last; exact .semi (prev a)
    | semi last => cases last; simpa using prev a
  | block _ _ prev inner =>
    obtain ⟨us,vs,rfl,a,b⟩ := d.divide
    obtain ⟨left,right,rfl,start,stop⟩ := b.divide
    cases start with
    | keep body =>
      cases stop with
      | keep last => cases last; exact .block (prev a) (inner body)

private theorem erase_virtual (steps : Steps c goal args before ts out ms rs) :
    Drops (out.flatMap Token.text) (ts.flatMap Token.text) := by
  induction steps with
  | finish => exact .nil
  | eof => exact .semi .nil
  | copy _ _ next => exact next.copy _
  | insert _ _ next => exact .semi (next.copy _)

/-- The reverse sequence code obtained from the actual primary
derivation enumerates exactly the punctuation of a balanced source. -/
private theorem from_code (seq : Sequence) :
    ∃ xs : Source, Balanced xs ∧ (xs.map Fin.val).reverse = seq.code := by
  induction seq with
  | nil => exact ⟨[],.nil,rfl⟩
  | semi _ prev =>
    obtain ⟨xs,h,eq⟩ := prev
    exact ⟨_,.semi h,by simp [Sequence.code,eq]; rfl⟩
  | block _ _ prev inner =>
    obtain ⟨xs,h,eq⟩ := prev
    obtain ⟨ys,k,body⟩ := inner
    exact ⟨_,.block h k,by simp [Sequence.code,eq,body]; exact ⟨rfl,rfl⟩⟩

private theorem augmented_balanced (p : Parse c goal [] ts) (punct : punctuation ts)
    (kind : goal = .Script ∨ goal = .Module) : Balanced (ts.flatMap Token.text) := by
  obtain ⟨seq,word,_⟩ := top p punct kind
  obtain ⟨xs,h,eq⟩ := from_code seq
  have same : (ts.flatMap Token.text).map Fin.val = xs.map Fin.val := by
    rw [List.map_flatMap]
    exact List.reverse_inj.mp (word.trans eq.symm)
  have agree : ts.flatMap Token.text = xs := (List.map_inj_right (f := Fin.val) (fun _ _ => Fin.ext)).mp same
  exact agree.symm ▸ h

private def triviaNT : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
   .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,
   .SingleLineHTMLCloseComment,.SingleLineDelimitedComment,.HTMLCloseComment,
   .WhiteSpaceSequence,.SingleLineDelimitedCommentSequence]

/-- Even the Annex B comment alternatives require a different first
code point. This excludes arbitrary-length discarded input elements. -/
private theorem no_discard {p : CodePoint} (mark : Mark p) :
    ¬trivia c (p :: xs) ys := by
  have cert : ParseFailure.Closed c triviaNT p = true := by
    rcases mark with rfl|rfl|rfl
    all_goals rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl
  rintro (d|d|d|d|d)
  all_goals exact ParseFailure.Closed.noLexical cert (by decide) d

private theorem original_source (scan : Scan c first pending gs src ts)
    (only : ∀ p ∈ src, Mark p) : ts.flatMap Token.text = src := by
  induction scan with
  | endOfInput => rfl
  | @discard _ _ _ _ chunk _ _ _ _ step skip _ _ =>
    have eq := step.parts
    rw [eq] at only skip
    have nonempty := step.nonempty
    cases chunk with
    | nil => contradiction
    | cons p ps => exact False.elim (no_discard (only p (.head _)) skip)
  | emit step _ _ ih =>
    rw [step.parts] at only ⊢
    rw [List.flatMap_cons,ih (fun p mem => only p (List.mem_append_right _ mem))]

theorem balanced (only : ∀ p ∈ src, Mark p)
    (parsed : RefinedText (entry.config f) entry.goal [] src n) : Balanced src := by
  have kind : entry.goal = .Script ∨ entry.goal = .Module := by
    cases entry <;> first | exact .inl rfl | exact .inr rfl
  have punct := from_source (by cases entry <;> rfl) parsed.text (within_marks only)
  cases parsed with
  | parsed lex d steps ref =>
    rw [restored_root d steps ref.refines] at punct
    have raw := augmented_balanced d (augmented steps punct) kind
    have actual := Drops.preserves raw (erase_virtual steps)
    rw [original_source lex.scan only] at actual
    exact actual

/-- Exact syntax criterion for the three-code-point alphabet, independent
of parsing budgets and valid for all source entry configurations. -/
theorem parsed_iff_balanced (entry : Entry) (f : Features)
    (only : ∀ p ∈ src, Mark p) :
    (∃ n, RefinedText (entry.config f) entry.goal [] src n) ↔ Balanced src :=
  ⟨fun ⟨_,parse⟩ => balanced only parse,BlockText.parsed entry f⟩

end Ecma262.Runtime.SourceDecision.Blocks

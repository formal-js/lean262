module

public import Ecma262.Runtime.DynamicEarlyAuditLexBoundary
public import Ecma262.Grammar.TemplateAudit.Scanner
public import Ecma262.Grammar.TokenAudit.FastString.Complete
public import Ecma262.Grammar.TriviaAudit.Reads

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexUnique
open Grammar TokenAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {g : Goal} {src rest rest1 rest2 chunk tail : Source}

private theorem quoted {q : CodePoint} (quote : FastString.Quote q)
    (h : lexical c g.nt (q :: src) rest) :
    ∃ chunk, Longest c g (q :: src) chunk rest ∧ ¬trivia c (q :: src) rest := by
  have body := (FastString.string_iff quote).mp ((FastString.only quote).mp h)
  obtain ⟨_,hit⟩ := FastString.complete quote body 0
  exact ⟨_,FastString.found quote hit,FastString.keep quote⟩

private theorem component {isTail : Bool} (ok : TemplateAudit.allows g isTail = true)
    (h : lexical c g.nt (TemplateAudit.opening isTail :: src) rest) :
    ∃ chunk, Longest c g (TemplateAudit.opening isTail :: src) chunk rest ∧
      ¬trivia c (TemplateAudit.opening isTail :: src) rest := by
  obtain ⟨kind,part,_,flag,eq,hit⟩ := TemplateAudit.project ok h
  rw [eq]
  exact ⟨part,TemplateAudit.longest (kind := kind) (by rw [flag]; exact ok) hit⟩

/-- Even in a goal allowing RegExp, a '}' without template-tail permission
is a single punctuator. The initial goal admits no such lexical step. -/
theorem brace (off : TemplateAudit.allows g true = false)
    (h : lexical c g.nt (125 :: src) rest) : src = rest := by
  have one := (TriviaAudit.singleton
    (show productions c .RightBracePunctuator = [⟨[],[.chars [125]],.always⟩] from rfl)).mp
    (TemplateAudit.no_tail off h)
  exact (List.cons.inj ((TriviaAudit.fixed [125]).mp one)).2

/-- For each of these four openers, recognition already implies
maximality under that goal, including the numeric follow restriction. -/
theorem matched (h : lexical c g.nt src rest)
    (starts : src.head? = some 34 ∨ src.head? = some 39 ∨
      src.head? = some 96 ∨ src.head? = some 125) :
    ∃ chunk, Longest c g src chunk rest ∧ ¬trivia c src rest := by
  cases src with
  | nil => simp at starts
  | cons p xs =>
    simp only [List.head?_cons,Option.some.injEq] at starts
    rcases starts with rfl|rfl|rfl|rfl
    · exact quoted (.inl rfl) h
    · exact quoted (.inr rfl) h
    · exact component (isTail := false) rfl h
    · cases off : TemplateAudit.allows g true with
      | true => exact component (isTail := true) off h
      | false =>
        have later : g ≠ .initial := by rintro rfl; exact TemplateAudit.no_initial_brace h
        have eq := brace off h
        subst rest
        exact ⟨[125],TemplateAudit.right_brace later off c xs,TemplateAudit.keep (tail := true)⟩

theorem unique (a : lexical c g.nt src rest1) (b : lexical c g.nt src rest2)
    (starts : src.head? = some 34 ∨ src.head? = some 39 ∨
      src.head? = some 96 ∨ src.head? = some 125) : rest1 = rest2 := by
  obtain ⟨_,x,_⟩ := matched a starts
  obtain ⟨_,y,_⟩ := matched b starts
  exact (x.unique y).2

/-- Appending the dynamic-function delimiter and the rest of the wrapper
cannot change the extent of an already recognized string or template
component. The goal must stay the same, particularly at '}'. -/
theorem extend (step : Longest c g src chunk rest)
    (starts : src.head? = some 34 ∨ src.head? = some 39 ∨
      src.head? = some 96 ∨ src.head? = some 125)
    (safe : LexBoundary.Safe tail) :
    Longest c g (src ++ tail) chunk (rest ++ tail) ∧ ¬trivia c (src ++ tail) (rest ++ tail) := by
  obtain ⟨part,longest,keep⟩ := matched ((LexBoundary.goal g safe).mpr step.recognized)
    (by cases src with | nil => simp at starts | cons => exact starts)
  have eq : part = chunk := List.append_cancel_right (longest.parts.symm.trans
    (by rw [step.parts,List.append_assoc]))
  subst part
  exact ⟨longest,keep⟩

end Ecma262.Runtime.DynamicEarlyAudit.LexUnique

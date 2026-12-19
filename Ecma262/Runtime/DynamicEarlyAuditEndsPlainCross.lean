module

public import Ecma262.Runtime.DynamicEarlyAuditEndsPlainRules
public import Ecma262.Grammar.HTMLComments.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar TriviaAudit HTMLComments
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Sufficient syntactic conditions on parameter text to isolate the appended LF.
Quotes may occur freely unless a line continuation could span the boundary. -/
structure Isolated (src : Source) : Prop where
  templates : ∀ p ∈ src, p.val ≠ 96 ∧ p.val ≠ 125
  comments : ∀ pre post, src ≠ pre ++ 47 :: 42 :: post
  strings : ∀ p ∈ src, p.val = 34 ∨ p.val = 39 →
    ∀ pre, src ≠ pre ++ [92] ∧ src ≠ pre ++ [92,13]

variable {c : Config} {src before more extra after : Source} {nt : NT} {p : CodePoint}

theorem Isolated.drop (h : Isolated (before ++ src)) : Isolated src where
  templates p m := h.templates p (List.mem_append_right _ m)
  comments a b e := h.comments (before ++ a) b (by rw [e,List.append_assoc])
  strings p m q a := by
    obtain ⟨one,two⟩ := h.strings p (List.mem_append_right _ m) q (before ++ a)
    exact ⟨fun e => one (by rw [e,List.append_assoc]),fun e => two (by rw [e,List.append_assoc])⟩

/-- Local version of the boundary condition for a single lexical probe.
Neither a template delimiter nor a block-comment opener later in the
fragment imposes any restriction here. -/
structure StartGuard (p : CodePoint) (src : Source) : Prop where
  templates : p.val ≠ 96 ∧ p.val ≠ 125
  comments : ∀ post, p :: src ≠ 47 :: 42 :: post
  strings : p.val = 34 ∨ p.val = 39 →
    ∀ pre, p :: src ≠ pre ++ [92] ∧ p :: src ≠ pre ++ [92,13]

theorem Isolated.start (iso : Isolated (p :: src)) : StartGuard p src where
  templates := iso.templates p (.head _)
  comments := iso.comments []
  strings := iso.strings p (.head _)

namespace Words

/-- An input element extends over the boundary exactly when its consumed
spelling contains the appended LF. Here `extra` is the consumed part of the
remaining wrapper, including its first `)` unless it is empty. -/
def Cross (c : Config) (k : NT) (src extra after : Source) : Prop :=
  lexical c k ((src ++ 10 :: extra) ++ after) after

theorem no_cross (ok : allowed false nt)
    (hit : Cross c nt src extra after) : False := by
  have h := lexical_word (quoted := false) (chunk := src ++ 10 :: extra) ok hit
  have := (h (src.map Fin.val) (extra.map Fin.val) (by rw [List.map_append]; rfl)).1
  contradiction

private theorem html_paren (c : Config) :
    ParseFailure.Closed c [.HTMLCloseComment,.WhiteSpace,.WhiteSpaceSequence,
      .SingleLineDelimitedComment,.SingleLineDelimitedCommentSequence] 41 := by
  rcases c with ⟨_|_,_|_,_,_,_,_⟩ <;> rfl

/-- In particular, the final CR of the parameters can combine with the LF
to form a LineTerminatorSequence. Annex B then requires an HTML close
comment starting at `)`, excluded by the generated initial-character rules. -/
theorem no_html_cross (web : Web c) (tail : 41 :: more = extra ++ after)
    (hit : Cross c .SingleLineHTMLCloseComment (p :: src) extra after) : False := by
  obtain ⟨mid,seq,close⟩ := (line_close web).mp hit
  rcases sequence.mp seq with ⟨q,eq,_,_⟩|eq
  · rw [←(List.cons.inj eq).2] at close
    exact no_cross (nt := .HTMLCloseComment) (src := src) (extra := extra) rfl close
  · cases src with
    | nil =>
      have e : extra ++ after = mid := (List.cons.inj (List.cons.inj eq).2).2
      rw [←e,←tail] at close
      exact ParseFailure.Closed.noLexical (html_paren c) (.head _) close
    | cons q xs =>
      rw [←(List.cons.inj (List.cons.inj eq).2).2] at close
      exact no_cross (nt := .HTMLCloseComment) (src := xs) (extra := extra) rfl close

private theorem no_multi (iso : StartGuard p src)
    (cut : ((p :: src ++ 10 :: extra) ++ after) = 47::42::more) : False := by
  cases src with
  | nil =>
    have : (10 : CodePoint) = 42 := (List.cons.inj (List.cons.inj cut).2).1
    contradiction
  | cons q xs =>
    obtain ⟨rfl,h⟩ := List.cons.inj cut
    obtain ⟨rfl,_⟩ := List.cons.inj h
    exact iso.comments xs rfl

theorem no_comment_start (iso : StartGuard p src) (tail : 41 :: more = extra ++ after)
    (hit : Cross c .Comment (p :: src) extra after) : False := by
  by_cases web : Web c
  · rcases (HTMLComments.comment web).mp hit with many|one|start|stop|flat
    · obtain ⟨_,⟨_,e,_,_⟩,_⟩ := multi_block web many
      exact no_multi iso e
    · exact no_cross (nt := .SingleLineComment) (src := p :: src) (extra := extra) rfl one
    · exact no_cross (nt := .SingleLineHTMLOpenComment) (src := p :: src) (extra := extra) rfl start
    · exact no_html_cross web tail stop
    · exact no_cross (nt := .SingleLineDelimitedComment) (src := p :: src) (extra := extra) rfl flat
  · have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right web
    unfold rulesComment at grammar
    rcases (alternatives grammar).mp hit with many|one
    · obtain ⟨_,eq,_⟩ := (multi web).mp many
      exact no_multi iso eq
    · exact no_cross (nt := .SingleLineComment) (src := p :: src) (extra := extra) rfl one

theorem no_comment (iso : Isolated (p :: src)) (tail : 41 :: more = extra ++ after)
    (hit : Cross c .Comment (p :: src) extra after) : False :=
  no_comment_start iso.start tail hit

end Words
end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary

module

public import Ecma262.Runtime.DynamicEarlyAuditEnds
public import Ecma262.Runtime.DynamicEarlyAuditEndsPlainCross

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar TriviaAudit
set_option maxRecDepth 8192

variable {c : Config} {g : Goal} {src rest extra after : Source} {p : CodePoint}

namespace Words

private theorem ends_in {suffix : Source} {ns : List Nat}
    (eq : src.map Fin.val = ns ++ suffix.map Fin.val) : ∃ pre, src = pre ++ suffix := by
  obtain ⟨prefixText,last,h,_,k⟩ := List.map_eq_append_iff.mp eq
  obtain rfl := (List.map_inj_right (fun _ _ h => Fin.ext h)).mp k
  exact ⟨prefixText,h⟩

private theorem no_quote_cross (iso : StartGuard p src)
    (hit : Cross c .StringLiteral (p :: src) extra after) : False := by
  have quote : p.val = 34 ∨ p.val = 39 := by
    apply Decidable.byContradiction
    intro bad
    have closed : ParseFailure.Closed c [.StringLiteral] p := by
      change ((34 != p.val) && ((39 != p.val) && true) && true) = true
      simp only [Bool.and_eq_true,bne_iff_ne,ne_eq]
      exact ⟨⟨fun eq => bad (.inl eq.symm),fun eq => bad (.inr eq.symm),trivial⟩,trivial⟩
    exact ParseFailure.Closed.noLexical closed (.head _) hit
  have h := lexical_word (nt := .StringLiteral) (quoted := true)
    (chunk := (p :: src) ++ 10 :: extra) rfl hit
  obtain ⟨_,pre,e|e⟩ := h ((p :: src).map Fin.val) (extra.map Fin.val)
    (by rw [List.map_append]; rfl)
  · obtain ⟨before,eq⟩ := ends_in (suffix := [92]) e
    exact (iso.strings quote before).1 eq
  · obtain ⟨before,eq⟩ := ends_in (suffix := [92,13]) e
    exact (iso.strings quote before).2 eq

private theorem no_template (iso : StartGuard p src) :
    ParseFailure.Closed c [.Template,.TemplateSubstitutionTail,.TemplateHead,
      .NoSubstitutionTemplate,.TemplateMiddle,.TemplateTail] p := by
  obtain ⟨a,b⟩ := iso.templates
  have left : (96 != p.val) = true := bne_iff_ne.mpr (Ne.symm a)
  have right : (125 != p.val) = true := bne_iff_ne.mpr (Ne.symm b)
  change (true && (true && (((96 != p.val) && true) && (((96 != p.val) && true) &&
    (((125 != p.val) && true) && (((125 != p.val) && true) && true)))))) = true
  rw [left,right]; rfl

/-- Uniform across all lexical goals, including both template-tail goals
and the initial hashbang goal. No longest-match premise is needed. -/
theorem no_start_cross (iso : StartGuard p src) (tail : 41 :: rest = extra ++ after)
    (hit : Cross c g.nt (p :: src) extra after) : False := by
  by_cases skip : trivia c (((p :: src) ++ 10 :: extra) ++ after) after
  · rcases skip with space|lt|comm|hash|html
    · exact no_cross (nt := .WhiteSpace) (src := p :: src) (extra := extra) rfl space
    · obtain ⟨_,eq,_⟩ := line.mp lt
      have size := congrArg List.length eq
      simp only [List.length_append,List.length_cons] at size
      omega
    · exact no_comment_start iso tail comm
    · exact no_cross (nt := .HashbangComment) (src := p :: src) (extra := extra) rfl hash
    · exact no_cross (nt := .HTMLCloseComment) (src := p :: src) (extra := extra) rfl html
  obtain ⟨n,mem,read⟩ := (TokenAudit.token_iff skip).mp hit
  have good : (TokenAudit.common ++ TokenAudit.extra g).all (fun k =>
      allowed false k || [NT.StringLiteral,.Template,.TemplateSubstitutionTail].contains k) := by
    cases g <;> rfl
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp good n mem) with ok|other
  · exact no_cross (src := p :: src) (extra := extra) ok read
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl|rfl|rfl
  · exact no_quote_cross iso read
  · exact ParseFailure.Closed.noLexical (no_template (c := c) iso) (.head _) read
  · exact ParseFailure.Closed.noLexical (no_template (c := c) iso) (.tail _ (.head _)) read

theorem no_goal_cross (iso : Isolated (p :: src)) (tail : 41 :: rest = extra ++ after)
    (hit : Cross c g.nt (p :: src) extra after) : False :=
  no_start_cross (g := g) iso.start tail hit

end Words

/-- This fragment excludes the start of a template, quoted string or block
comment. It admits slash punctuators, regular expressions, single-line
comments, identifier escapes and line terminators, subject to that test. -/
def Plain (src : Source) : Prop :=
  (∀ p ∈ src, p.val ∉ [34,39,96,125]) ∧ ∀ pre post, src ≠ pre ++ 47 :: 42 :: post

theorem Plain.isolated (h : Plain src) : Isolated src where
  templates p m := ⟨fun e => h.1 p m (by simp [e]),fun e => h.1 p m (by simp [e])⟩
  comments := h.2
  strings p m q _ := by rcases q with e|e <;> exact (h.1 p m (by simp [e])).elim

/-- A recognized input element beginning in the parameters must finish
before the wrapper's LF. The suffix after the close parenthesis is arbitrary. -/
theorem StartGuard.recognition (iso : StartGuard p src)
    (read : lexical c g.nt ((p :: src) ++ 10 :: 41 :: rest) after) :
    ∃ left, after = left ++ 10 :: 41 :: rest := by
  obtain ⟨part,parts⟩ := suffix (body := [.call g.nt []]) read
  rcases List.append_eq_append_iff.mp parts with ⟨extension,rfl,e⟩|⟨left,_,e⟩
  · cases extension with
    | nil => exact ⟨[],e.symm⟩
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj e
      rw [parts] at read
      exact (Words.no_start_cross (g := g) iso tail read).elim
  · exact ⟨left,e⟩

theorem Isolated.recognition (iso : Isolated src) (ne : src ≠ [])
    (read : lexical c g.nt (src ++ 10 :: 41 :: rest) after) :
    ∃ left, after = left ++ 10 :: 41 :: rest := by
  cases src with
  | nil => contradiction
  | cons => exact iso.start.recognition (g := g) read

theorem Ends.isolated (c : Config) (rest : Source) (iso : Isolated src) :
    Ends c src (10 :: 41 :: rest) := by
  rintro left right rfl ne g chunk after step
  exact iso.drop.recognition (g := g) ne step.recognized

theorem Ends.plain (c : Config) (rest : Source) (h : Plain src) :
    Ends c src (10 :: 41 :: rest) := Ends.isolated c rest h.isolated

theorem Ends.simple (c : Config) (rest : Source) (h : ∀ p ∈ src, p.val ∉ [34,39,47,96,125]) :
    Ends c src (10 :: 41 :: rest) := by
  apply Ends.plain c rest
  constructor
  · intro p m
    have := h p m
    simp at this ⊢
    exact ⟨this.1,this.2.1,this.2.2.2⟩
  · rintro a b rfl
    exact h 47 (by simp) (by decide)

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary

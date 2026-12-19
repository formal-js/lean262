import Ecma262.Grammar.Chart.GoalSelection
import Ecma262.Grammar.ASI.Examples.Debugger

namespace Checks.ChartProbes
open Ecma262.Grammar ASI Chart.Probes

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem middle (c : Config) (line : Bool) (suffix : Stream) :
    atToken c .TemplateSpans [] [] (sample .TemplateMiddle line) suffix
      .other false (some .TemplateMiddle) := by
  refine Reaches.call (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) trivial ?_
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .token (sample_lex (.inr (.inl rfl)) _ _ _ _)

theorem tail (c : Config) (line : Bool) (suffix : Stream) :
    atToken c .TemplateSpans [] [] (sample .TemplateTail line) suffix
      .other false (some .TemplateTail) := by
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .token (sample_lex (.inr (.inr rfl)) _ _ _ _)

def keyword : Token := ⟨[116,104,114,111,119],false,[]⟩

/-- Both line flags can occur in a restricted-token probe. A line
terminator affects insertion after the lexical goal has been chosen. -/
theorem restricted_regex (c : Config) (line : Bool) :
    atToken c .ThrowStatement [] [keyword] (sample .RegularExpressionLiteral line) []
      .other true (some .RegularExpressionLiteral) := by
  refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  refine .prior (part := [keyword]) (suffix := []) ⟨.word rfl .done⟩ (.restricted ?_)
  iterate 20 refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .call (r := ⟨[],[.token .RegularExpressionLiteral []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) trivial (.token (sample_lex (.inl rfl) _ _ _ _))

theorem throw_permits (c : Config) :
    permits c .ThrowStatement [] [keyword] .RegularExpressionLiteral := by
  apply (Chart.Probes.permits_iff rfl (.inl rfl)).mpr
  exact ⟨_,List.mem_cons_self,_,_,restricted_regex c false⟩

/-- A negative decision for all roles and gaps, including both possible
line flags, before the debugger statement's semicolon. -/
theorem debugger_rejects (t : Token) (member : t ∈ samples .RegularExpressionLiteral)
    (role : SemicolonRole) (gap : Bool) :
    ¬atToken {} .Script [] [Examples.Debugger.keyword] t [] role gap
      (some .RegularExpressionLiteral) := by
  intro reached
  apply Examples.Debugger.divOnly
  exact (Chart.Probes.permits_iff rfl (.inl rfl)).mpr ⟨t,member,role,gap,reached⟩

theorem transported (c : Config) (before : Stream) (t : Token) (line : t.lineBefore = true)
    (left right : Stream)
    (d : atToken c .Module [] before t left role gap (some .TemplateTail)) :
    atToken c .Module [] before ⟨[125,96],true,[10]⟩ right role gap (some .TemplateTail) := by
  have h := Chart.Probes.replace (.inr (.inr rfl)) d rfl rfl right
  rw [line] at h
  exact h


open Chart GoalSelection

private inductive Spans : List Atom → Prop where
  | start : Spans [.call .TemplateSpans []]
  | tail : Spans [.token .TemplateTail []]
  | list : Spans [.call .TemplateMiddleList args,.token .TemplateTail []]
  | next : Spans (.call .TemplateMiddleList args :: .token .TemplateMiddle [] :: body)
  | middle : Spans (.token .TemplateMiddle [] :: body)

private theorem span_kind (path : Reaches c t [] env parent body before role gap kind)
    (shape : Spans body) (initial : before = []) :
    kind = some .TemplateMiddle ∨ kind = some .TemplateTail := by
  induction path with
  | word => cases shape
  | token =>
    cases shape
    · exact .inr rfl
    · exact .inl rfl
  | restricted | take => cases shape
  | prior past next ih =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp initial
    cases shape with
    | start | tail => cases next
    | list => exact ih .tail rfl
    | next => exact ih .middle rfl
    | middle =>
      obtain ⟨d⟩ := past
      cases d with
      | token _ after => cases after
  | @call _ r _ _ _ _ _ _ _ _ member _ _ _ ih =>
    cases shape with
    | start =>
      change r ∈ rulesTemplateSpans at member
      simp only [rulesTemplateSpans,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact ih .tail initial
      · exact ih .list initial
    | list | next =>
      change r ∈ rulesTemplateMiddleList at member
      simp only [rulesTemplateMiddleList,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact ih .middle initial
      · exact ih .next initial

private def refuses (test : Prefix.Filter) : Bool :=
  [SemicolonRole.emptyStatement,.forSeparator,.doWhileEnd,.other].all fun role =>
    !test role (some .TemplateMiddle) && !test role (some .TemplateTail)

private theorem no_hit (ok : refuses test = true) :
    ¬Prefix.Reached c t [] test (GoalSelection.root .TemplateSpans [] []) := by
  rintro ⟨role,gap,kind,reach,yes,_⟩
  have mem : role ∈ [SemicolonRole.emptyStatement,.forSeparator,.doWhileEnd,.other] := by
    cases role <;> simp
  have exclusion := List.all_eq_true.mp ok role mem
  rcases span_kind reach .start rfl with rfl|rfl <;> simp [yes] at exclusion

/-- A small checked oracle for TemplateSpans. It deliberately fails
outside the three calls needed to determine this lexical goal. -/
def askSpans (c : Config) : Ask String c .TemplateSpans [] [] := fun t test =>
  if no : refuses test then .ok (.isFalse (no_hit no))
  else if yes : test .other (some .TemplateMiddle) then
    if eq : t = sample .TemplateMiddle false then
      .ok (.isTrue ⟨.other,false,some .TemplateMiddle,eq.symm ▸ middle c false [],yes,rfl⟩)
    else .error "unexpected token"
  else .error "unexpected test"

theorem selects_tail (c : Config) :
    (selectGoal rfl [] false (askSpans c)).map Subtype.val = .ok (false,true) := by
  rfl

theorem initial_no_probes (c : Config) :
    (selectGoal (c := c) (goal := .Script) (args := []) rfl [] true
      (fun _ _ => .error ())).map Subtype.val = .ok (false,false) := rfl

theorem query_error (c : Config) :
    selectGoal (c := c) (goal := .Script) (args := []) rfl [] false
      (fun t _ => .error t) = .error (sample .RegularExpressionLiteral false) := rfl

end Checks.ChartProbes

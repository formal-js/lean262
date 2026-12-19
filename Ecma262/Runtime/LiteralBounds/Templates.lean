module

public import Ecma262.Runtime.LiteralBounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralBounds
open Grammar

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {r : Realm} {literal t : Node} {ts : List Node} {p : TemplatePart} {ps : List TemplatePart}

/-- A raw value is mandatory. A cooked value is mandatory unless the
template token contains NotEscapeSequence, which yields undefined. -/
theorem part_iff (t : Node) :
    (∃ p, templatePart t = some p) ↔ (∃ s, trv t = some s) ∧
      (t.contains .NotEscapeSequence = true ∨ ∃ s, tv t = some s) := by
  cases raw : trv t <;> cases invalid : t.contains .NotEscapeSequence <;>
    cases cooked : tv t <;> simp [templatePart,templateString,raw,invalid,cooked]

theorem component (h : templatePart t = some p) :
    cooked t = p.cooked ∧ trv t = some p.raw ∧
      (p.cooked.isSome = true ↔ t.contains .NotEscapeSequence = false) := by
  cases raw : trv t <;> cases invalid : t.contains .NotEscapeSequence <;>
    cases value : tv t <;> simp [templatePart,templateString,raw,invalid,value] at h <;>
    subst p <;> simp [cooked,invalid,value]

/-- Pairing the two projections gives the original runtime
representation, with no change on any input. -/
theorem part_eq (t : Node) :
    templatePart t = (do
      let raw ← trv t
      if t.contains .NotEscapeSequence then return ⟨none,raw⟩
      return ⟨some (← tv t),raw⟩) := by
  cases raw : trv t <;> cases invalid : t.contains .NotEscapeSequence <;>
    cases value : tv t <;> simp [templatePart,templateString,raw,invalid,value]

theorem projections (h : templatePart t = some p) :
    templateString t false = some p.cooked ∧ templateString t true = some (some p.raw) := by
  obtain ⟨eq,raw,_⟩ := component h
  rw [← eq]
  unfold cooked
  cases invalid : t.contains .NotEscapeSequence <;> cases value : tv t <;>
    simp [templateString,invalid,value,raw]
  simp [templatePart,templateString,invalid,value,raw] at h

theorem undefined_iff (token : Node) (raw : Bool) :
    templateString token raw = some none ↔
      raw = false ∧ token.contains .NotEscapeSequence = true := by
  cases raw <;> cases h : token.contains .NotEscapeSequence <;>
    simp [templateString,h]

theorem cons_iff (t : Node) (ts : List Node) (ps : List TemplatePart) :
    (t :: ts).mapM templatePart = some ps ↔
      ∃ p rest, templatePart t = some p ∧ ts.mapM templatePart = some rest ∧ ps = p :: rest := by
  cases head : templatePart t <;> cases tail : ts.mapM templatePart <;>
    simp [List.mapM_cons,head,tail,eq_comm]

theorem paired_lists (h : templateParts literal = some ps) :
    templateStrings literal false = some (ps.map TemplatePart.cooked) ∧
    templateStrings literal true = some (ps.map (fun p => some p.raw)) := by
  unfold templateStrings
  unfold templateParts at h
  generalize templateTokens literal = tokens at *
  induction tokens generalizing ps with
  | nil => simp at h; subst ps; simp
  | cons t ts ih =>
    obtain ⟨p,rest,head,tail,rfl⟩ := (cons_iff _ _ _).mp h
    obtain ⟨first,second⟩ := projections head
    obtain ⟨left,right⟩ := ih tail
    simp [List.mapM_cons,first,second,left,right]

theorem parts_iff (literal : Node) :
    (∃ ps, templateParts literal = some ps) ↔
      ∀ t ∈ templateTokens literal, (∃ s, trv t = some s) ∧
        (t.contains .NotEscapeSequence = true ∨ ∃ s, tv t = some s) := by
  unfold templateParts
  induction templateTokens literal with
  | nil => simp
  | cons t ts ih =>
    simp only [← part_iff] at ih
    simp only [cons_iff,List.forall_mem_cons,← part_iff,← ih]
    constructor
    · rintro ⟨_,p,ps,head,tail,_⟩
      exact ⟨⟨p,head⟩,⟨ps,tail⟩⟩
    · rintro ⟨⟨p,head⟩,⟨ps,tail⟩⟩
      exact ⟨_,p,ps,head,tail,rfl⟩

theorem cooked_eq (token : Node) :
    cooked token = (templateString token false).join := by
  cases h : token.contains .NotEscapeSequence <;> cases v : tv token <;>
    simp [cooked,templateString,h,v]

private theorem cooked_defined {tokens : List Node} {values : List (Option JSString)}
    (result : tokens.mapM (templateString · false) = some values) :
    tokens.all (fun t => !t.contains .NotEscapeSequence) = values.all Option.isSome := by
  induction tokens generalizing values with
  | nil => simp at result; subst values; rfl
  | cons t ts ih =>
    cases head : templateString t false <;> cases tail : ts.mapM (templateString · false) <;>
      simp [List.mapM_cons,head,tail] at result
    rename_i v rest
    subst values
    have eq : (!t.contains .NotEscapeSequence) = v.isSome := by
      have test := undefined_iff t false
      rw [head] at test
      cases v <;> simp at test <;> simp [test]
    rw [List.all_cons,List.all_cons,eq,ih tail]

/-- The early errors agree with cooked TemplateStrings whenever that
list has a specified value. No TRV bound is needed for this theorem. -/
theorem early_values_iff {values : List (Option JSString)}
    (result : templateStrings (.production .TemplateLiteral span env cs) false = some values) :
    validTemplate (.production .TemplateLiteral span env cs) = true ↔
      values.length < 2^32 ∧ (env .Tagged = true ∨ ∀ v ∈ values, v.isSome = true) := by
  have len := templateStrings_length _ _ result
  have esc := cooked_defined result
  simp [validTemplate,← len,esc,List.all_eq_true]

theorem length_and_escapes (converted : ts.mapM templatePart = some ps) :
    ts.length = ps.length ∧
    ts.all (fun t => !t.contains .NotEscapeSequence) = ps.all (·.cooked.isSome) := by
  induction ts generalizing ps with
  | nil => simp at converted; subst ps; simp
  | cons t ts ih =>
    obtain ⟨p,rest,h,tail,rfl⟩ := (cons_iff _ _ _).mp converted
    obtain ⟨len,valid⟩ := ih tail
    have eq : (!t.contains .NotEscapeSequence) = p.cooked.isSome := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',(component h).2.2]
    simp only [List.length_cons,len,List.all_cons,valid,eq,and_self]

/-- The early error test agrees with the values passed to the tag
on every representable template, including undefined components. -/
theorem early_iff (converted : templateParts (.production .TemplateLiteral span env cs) = some ps) :
    validTemplate (.production .TemplateLiteral span env cs) = true ↔
      ps.length < 2^32 ∧ (env .Tagged = true ∨ ∀ p ∈ ps, p.cooked.isSome = true) := by
  obtain ⟨len,valid⟩ := length_and_escapes converted
  simp [validTemplate,len,valid,List.all_eq_true]

theorem spans_eq (converted : ts.mapM templatePart = some ps) (prev : Option JSString)
    (subs : List Evaluation) : spans r prev ts subs = Runtime.templateSpans r prev ps subs := by
  induction ts generalizing ps prev subs with
  | nil => simp at converted; subst ps; rfl
  | cons t ts ih =>
    obtain ⟨p,rest,h,tail,rfl⟩ := (cons_iff _ _ _).mp converted
    have eq := (component h).1
    cases subs with
    | nil =>
      cases ts with
      | nil => simp at tail; subst rest; simp only [spans,Runtime.templateSpans,eq]; cases p.cooked <;> rfl
      | cons t ts => obtain ⟨_,_,_,_,rfl⟩ := (cons_iff _ _ _).mp tail; rfl
    | cons e es =>
      simp only [spans,Runtime.templateSpans,eq,ih tail]; cases p.cooked <;> rfl

theorem untagged_eq (converted : ts.mapM templatePart = some ps) (subs : List Evaluation) :
    untagged r ts subs = Runtime.templateEvaluation r ps subs := by
  cases ts with
  | nil => simp at converted; subst ps; rfl
  | cons t ts =>
    obtain ⟨p,rest,h,tail,rfl⟩ := (cons_iff _ _ _).mp converted
    have eq := (component h).1
    cases subs with
    | nil =>
      cases ts with
      | nil => simp at tail; subst rest; simp only [untagged,Runtime.templateEvaluation,eq]; cases p.cooked <;> rfl
      | cons t ts => obtain ⟨_,_,_,_,rfl⟩ := (cons_iff _ _ _).mp tail; rfl
    | cons e es =>
      simp only [untagged,Runtime.templateEvaluation,eq,spans_eq tail]; cases p.cooked <;> rfl

theorem templateEvaluation_eq (h : templateParts literal = some ps) (subs : List Evaluation) :
    templateEvaluation r literal subs = Runtime.templateEvaluation r ps subs :=
  untagged_eq h subs

theorem getTemplateObject_eq (h : templateParts literal = some ps) (site : TemplateSite) :
    getTemplateObject r site literal = Runtime.getTemplateObject r site ps := by
  simp only [getTemplateObject,h,Runtime.getTemplateObject]
  rfl

theorem arguments_eq (h : templateParts literal = some ps) (site : TemplateSite) (subs) :
    arguments r site literal subs = templateArguments r site ps subs := by
  simp only [arguments,templateArguments,getTemplateObject_eq h]

theorem taggedTemplate_eq (h : templateParts literal = some ps) (tag : Evaluation) (site)
    (subs : List Evaluation) (tail : Bool) :
    taggedTemplate r tag site literal subs tail = Runtime.taggedTemplate r tag site ps subs tail := by
  simp only [taggedTemplate,Runtime.taggedTemplate,arguments_eq h]

end Ecma262.Runtime.LiteralBounds

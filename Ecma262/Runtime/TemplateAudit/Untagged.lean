module

public import Ecma262.Runtime.TemplateAudit.Tagged
public import Ecma262.Runtime.OperatorsAudit.Coercion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ReferenceRecords OperatorsAudit
open LiteralBounds (cooked)

variable {δ : Dispatch} {r : Realm}

/-- The exact string-concatenation result, with no outcome at all
when the concatenation would exceed the language String bound. -/
def concatenate (units : Units) : Effect JSString :=
  fun h final out => final = h ∧ ∃ text : JSString, text.val = units ∧ out = .ok text

private def observed : {α : Type} → Command α → Effect α
  | _,.string units => concatenate units
  | _,_ => fun _ _ _ => True

private theorem observe {op : Command α} (step : Executes δ h op final out) :
    observed op h final out := by
  cases step <;> try exact True.intro
  case string => exact ⟨rfl,_,rfl,rfl⟩

theorem joined (units : Units) : run δ (buildString units) = concatenate units := by
  funext h final out
  apply propext
  constructor
  · intro ran
    cases ran with
    | step exec tail => cases tail; exact observe exec
  · rintro ⟨rfl,⟨us,bound⟩,eq,rfl⟩
    change us = units at eq
    subst units
    exact .step (.string bound) .done

/-- GetValue and ToString are separate observable operations. The
coercion relation expands ToPrimitive calls and their abrupt exits. -/
def interpolate (δ : Dispatch) (r : Realm) (expr : Evaluation) : Effect JSString :=
  followed (evaluateValue δ r expr) fun v => coercion δ (toJSString r.options v)

theorem interpolated (expr : Evaluation) :
    run δ (templateSubString r expr) = interpolate δ r expr := by
  simp only [templateSubString,Bind.bind,run_bind,run_eval,run_coercion,interpolate]

def segment (δ : Dispatch) (r : Realm) (prior : Effect (Option JSString)) (step : Node × Evaluation) :
    Effect (Option JSString) :=
  followed prior fun previous =>
    match cooked step.1 with
    | none => unavailable
    | some middle =>
      followed (interpolate δ r step.2) fun value =>
      followed (concatenate ((previous.getD JSString.empty).val ++ middle.val ++ value.val)) fun s =>
        success (some s)

def finish (last : Node) (previous : Option JSString) : Effect JSString :=
  match cooked last with
  | none => unavailable
  | some value =>
    match previous with
    | none => success value
    | some middle => concatenate (middle.val ++ value.val)

/-- The specification evaluates the left-recursive TemplateMiddleList
before it evaluates TemplateTail. The fold is over complete effects,
so an abrupt prefix blocks all later evaluations. -/
def middleList (δ : Dispatch) (r : Realm) (middle : List (Node × Evaluation)) :
    Effect (Option JSString) :=
  middle.foldl (segment δ r) (success none)

theorem middle_snoc (middle : List (Node × Evaluation)) (item : Node × Evaluation) :
    middleList δ r (middle ++ [item]) = segment δ r (middleList δ r middle) item := by
  simp only [middleList,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem list_fold (middle : List (Node × Evaluation)) (last : Node)
    (prior : Effect (Option JSString)) :
    followed (middle.foldl (segment δ r) prior) (finish last) =
    followed prior fun previous => run δ (LiteralBounds.spans r previous
      (middle.map Prod.fst ++ [last]) (middle.map Prod.snd)) := by
  induction middle generalizing prior with
  | nil =>
    congr 1
    funext prev
    cases prev <;> cases eq : cooked last <;>
      simp only [finish,List.map_nil,List.nil_append,LiteralBounds.spans,eq,pure,run_done,
        run_missing,joined]
  | cons pair middle ih =>
    obtain ⟨t,e⟩ := pair
    rw [List.foldl_cons,ih]
    cases eq : cooked t <;>
      simp only [segment,eq,List.map_cons,List.cons_append,LiteralBounds.spans,Bind.bind,
        run_bind,interpolated,joined,CallAudit.followed_assoc,followed_success,
        Ecma262.Runtime.ReferenceRecords.followed_unavailable,run_missing]

theorem spans (middle : List (Node × Evaluation)) (last : Node) :
    run δ (LiteralBounds.spans r none (middle.map Prod.fst ++ [last]) (middle.map Prod.snd)) =
      followed (middleList δ r middle) (finish last) := by
  rw [middleList,list_fold,followed_success]

def evaluateSubstitutions (δ : Dispatch) (r : Realm) (head : Node) (first : Evaluation)
    (middle : List (Node × Evaluation)) (last : Node) : Effect Operand :=
  match cooked head with
  | none => unavailable
  | some text =>
    followed (interpolate δ r first) fun value =>
    followed (followed (middleList δ r middle) (finish last)) fun tail =>
    followed (concatenate (text.val ++ value.val ++ tail.val)) fun result =>
      success (.value (.string result))

/-- Evaluation for extracted template syntax. It only demands cooked
strings and never calls TemplateStrings with the raw flag. -/
theorem untagged (middle : List (Node × Evaluation)) (first : Evaluation)
    (tokens : templateTokens literal = head :: (middle.map Prod.fst ++ [last])) :
    run δ (LiteralBounds.templateEvaluation r literal (first :: middle.map Prod.snd)) =
      evaluateSubstitutions δ r head first middle last := by
  cases eq : cooked head <;>
    simp only [LiteralBounds.templateEvaluation,tokens,LiteralBounds.untagged,evaluateSubstitutions,
      eq,Bind.bind,pure,run_bind,run_done,run_missing,interpolated,spans,joined]

theorem untagged_parts (middle : List (Node × Evaluation)) (first : Evaluation)
    (tokens : templateTokens literal = head :: (middle.map Prod.fst ++ [last]))
    (converted : templateParts literal = some parts) :
    run δ (Runtime.templateEvaluation r parts (first :: middle.map Prod.snd)) =
      evaluateSubstitutions δ r head first middle last := by
  rw [← LiteralBounds.templateEvaluation_eq converted,untagged middle first tokens]

end Ecma262.Runtime.TemplateAudit

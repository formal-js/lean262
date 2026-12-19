module

public import Ecma262.Runtime.LiteralBounds.Conversion
public import Ecma262.Runtime.LiteralBounds.Templates

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralBounds
open Grammar

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {site : TemplateSite}
  {literal t : Node} {ts : List Node} {us : Units} {obj : ObjectId}

private def observation (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.resolve none,_ => False
  | _,.templateObject r site,out => h' = h ∧ out = .ok (h.templates r.identity site)
  | _,.string us,_ => us.length < 2^53
  | _,_,_ => True

private theorem observed {cmd : Command α} (step : Executes δ h cmd h' out) :
    observation h h' cmd out := by
  cases step <;> try exact True.intro
  case templateObject => exact ⟨rfl,rfl⟩
  case string bound => exact bound

theorem unavailable {out : Outcome α} : ¬Runs δ h (required none) h' out := Runs.not_required

/-- The ordinary concatenation operation used after substitutions also
has no result when the resulting code units do not fit in a String. -/
theorem concat_overflow (big : 2^53 ≤ us.length) :
    ¬Runs δ h (buildString us) h' out := by
  intro run
  cases run with
  | step step _ => exact (Nat.not_lt.mpr big) (observed step)

theorem regexp_unavailable (read : RegExp.literalText literal = some (body,flags))
    (big : 2^53 ≤ width body) : ¬Runs δ h (regExpEvaluation r literal) h' out := by
  rw [regExpEvaluation_overflow r read big]
  exact unavailable

theorem tagged_hit (seen : h.templates r.identity site = some obj) :
    Runs δ h (getTemplateObject r site literal) h (.ok obj) := by
  refine .step .templateObject ?_
  rw [seen]
  exact .done

theorem tagged_miss (miss : h.templates r.identity site = none)
    (missing : templateParts literal = none) :
    ¬Runs δ h (getTemplateObject r site literal) h' out := by
  intro run
  cases run with
  | step step next =>
    obtain ⟨rfl,rfl⟩ := observed step
    rw [miss] at next
    simp only [missing] at next
    exact unavailable next

theorem tagged_raw_overflow (miss : h.templates r.identity site = none)
    (member : t ∈ templateTokens literal)
    (raw : Template.rawComponent t = some us) (big : 2^53 ≤ us.length) :
    ¬Runs δ h (getTemplateObject r site literal) h' out := by
  apply tagged_miss miss
  cases parts : templateParts literal with
  | none => rfl
  | some ps =>
    have rawExists := ((parts_iff literal).mp ⟨ps,parts⟩ t member).1
    obtain ⟨us',eq,small⟩ := (trv_iff t).mp rawExists
    rw [raw] at eq
    cases eq
    omega

theorem untagged_single (only : templateTokens literal = [t])
    (ok : t.contains .NotEscapeSequence = false) (value : tv t = some text) :
    templateEvaluation r literal [] = .done (.value (.string text)) := by
  simp only [templateEvaluation,only,untagged,cooked,ok,Bool.false_eq_true,ite_false,value]
  rfl

theorem cooked_overflow (units : Template.cookedUnits t = some us) (big : 2^53 ≤ us.length) :
    cooked t = none := by
  have tooLong : ¬us.length < 2^53 := Nat.not_lt.mpr big
  simp [cooked,tv,units,fromUnits,tooLong]

theorem untagged_overflow (only : templateTokens literal = [t])
    (units : Template.cookedUnits t = some us) (big : 2^53 ≤ us.length) :
    ¬ Runs δ h (templateEvaluation r literal []) h' out := by
  simp only [templateEvaluation,only,untagged,cooked_overflow units big]
  exact unavailable

theorem missing_middle (missing : cooked t = none) (previous : Option JSString)
    (e : Evaluation) (subs : List Evaluation) :
    spans r previous (t :: ts) (e :: subs) = required none := by
  simp only [spans,missing]

theorem substitution_first (value : cooked t = some text) (e : Abrupt) (subs : List Evaluation) :
    untagged r (t :: ts) (.fail e :: subs) = .fail e := by
  simp only [untagged,value]
  rfl

end Ecma262.Runtime.LiteralBounds

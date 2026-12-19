import Ecma262.Runtime.JSONAgreement
import Checks.JSONReader
import Checks.JSONScriptEvaluation

namespace Checks.JSONAgreement
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Numeric rounding can change the projected values, but never the
refined Script or which source spelling belongs to a literal. -/
theorem policy_independent (s : JSString) (x : Grammar.JSONReader.Parsed a s)
    (y : Grammar.JSONReader.Parsed b s) :
    x.refined = y.refined ∧ Script.project a y.refined = some x.tree ∧
      Script.project b x.refined = some y.tree := by
  have eq := (Runtime.JSONAgreement.canonical y).mp x.derived
  rw [eq]
  exact ⟨rfl,eq ▸ x.projections.2,y.projections.2⟩

/-- Mixed trivia, an array, a negative exponent-form zero, an escaped
string and two occurrences of the same property name. -/
theorem nested (choice : NumericText.Choice) (r : Realm) (reviver : Value)
    (x : ASI.RefinedText {} .Script [] (Script.wrapped JSONReader.exampleText) node) :
    Script.project choice node = some JSONReader.expected ∧
      SourceCode.checkMode .script {} node true = .ok () ∧
      JSON.parse r (.string JSONReader.exampleText) reviver =
        Script.parseFromScript r node reviver := by
  have doc : Parser.document choice JSONReader.exampleText = some JSONReader.expected := rfl
  have valid := (JSONText.exact _ _).mp ⟨_,doc⟩
  obtain ⟨_,d⟩ := Runtime.JSONAgreement.derived r _ valid x
  exact ⟨(Runtime.JSONAgreement.projection choice valid x).trans doc,d.checked,d.parse reviver⟩

theorem surrogate_spelling (choice : NumericText.Choice)
    (x : ASI.RefinedText {} .Script [] (Script.wrapped JSONReader.mixed) node) :
    Script.project choice node =
      some (.atom JSONReader.raw (.string JSONReader.decoded)) ∧
    rawTokens node.span = Script.wrapped JSONReader.mixed := by
  have doc : Parser.document choice JSONReader.mixed =
      some (.atom JSONReader.raw (.string JSONReader.decoded)) := rfl
  let reader := (Grammar.JSONReader.accepted _ _ doc).val
  rw [(Runtime.JSONAgreement.canonical reader).mp x]
  exact ⟨reader.projections.2.trans (congrArg some (Grammar.JSONReader.accepted _ _ doc).property),
    reader.spans.2⟩

/-- The concrete heap effect of duplicate names holds for *every* parse,
including parses selected without any early-error premise. -/
theorem duplicate_proto (r : Realm) (h : Heap) (obj : ObjectId) (fresh : h.objects obj = none) :
    let text := lit "{\"__proto__\":null,\"__proto__\":true}"
    let protoKey := key "__proto__"
    let base := Ordinary.create (some r.objectProto)
    let first := base.put protoKey ⟨.data .null true,true,true⟩
    let last := first.put protoKey ⟨.data (.boolean true) true,true,true⟩
    let h₁ := h.set obj {base}
    let h₂ := h₁.set obj {base := first}
    ∀ node, ASI.RefinedText {} .Script [] (Script.wrapped text) node →
      Runs (objectDispatch r) h (Script.parseFromScript r node .undefined)
        (h₂.set obj {base := last}) (.ok (.object obj)) := by
  intro text protoKey base first last h₁ h₂ node x
  obtain ⟨n,_,d,run⟩ := JSONScriptEvaluation.duplicate_proto r h obj fresh
  cases Runtime.JSONAgreement.unique text d.text d.parsed x
  exact run

end Checks.JSONAgreement

import Ecma262.Grammar.JSONScript.Projection
import Checks.JSONScriptStructure

namespace Checks.JSONScriptProjection
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem duplicate_fields (choice : NumericText.Choice) :
    let s := lit "{\"\":[\n-0,[]],\"\":{}}"
    ∃ w : Script.Witness s,
      Script.project choice (root w.derivation) = some JSONScriptStructure.doc := by
  intro s
  exact project_document (JSONScriptStructure.authentic choice).1

theorem signed_zero (choice : NumericText.Choice) :
    let s := lit " \r\n-0.0e+2\t"
    ∃ w : Script.Witness s, Script.project choice (root w.derivation) =
      some (.atom (lit "-0.0e+2") (.number .negZero)) := by
  intro s
  apply project_document
  rfl

theorem primitive_sources (choice : NumericText.Choice) :
    let s := lit "[true,false,null,\"\\u0041\",0]"
    ∃ w : Script.Witness s, Script.project choice (root w.derivation) =
      some (.array [.atom (lit "true") (.boolean true),.atom (lit "false") (.boolean false),
        .atom (lit "null") .null,.atom (lit "\"\\u0041\"") (.string (lit "A")),
        .atom (lit "0") (.number .zero)]) := by
  intro s
  apply project_document
  rfl

theorem same_program (r : Realm) :
    let s := lit "{\"\":[\n-0,[]],\"\":{}}"
    ∃ w : Script.Witness s, Script.checked r s w = parseJSON r s := by
  intro s
  exact checked_document r s (JSONScriptStructure.authentic r.options.roundUp).1

theorem rejects_separated_sign (choice : NumericText.Choice) :
    ¬ JSONText.Text (UTF16.stringToCodePoints (lit "- 0")) := by
  rw [← JSONText.exact choice]
  rintro ⟨_,h⟩
  change (none : Option Tree) = some _ at h
  contradiction

end Checks.JSONScriptProjection

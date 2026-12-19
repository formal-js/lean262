import Ecma262.Grammar.JSONScript.Early

namespace Checks.JSONScriptEarly
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem duplicate_proto (choice : NumericText.Choice) :
    let text := lit "{\"__proto__\":null,\"\\u005f_proto__\":[true]}"
    let tree := Tree.object [(lit "__proto__",.atom (lit "null") .null),
      (lit "__proto__",.array [.atom (lit "true") (.boolean true)])]
    ∃ n, ASI.RefinedText {} .Script [] (Script.wrapped text) n ∧
      Script.project choice n = some tree ∧
      ExpressionErrors.check {} false true n = .ok () ∧
      SourceCode.checkMode .script {} n true = .ok () := by
  intro text tree
  have doc : Parser.document choice text = some tree := rfl
  obtain ⟨_,n,_,_,parsed,_,project,script,cert⟩ := certified_document doc
  exact ⟨n,parsed,project,cert.checked,cert.sourceChecked script⟩

theorem quoted_directive (choice : NumericText.Choice) :
    let text := lit "\"use strict\""
    ∃ n, ASI.RefinedText {} .Script [] (Script.wrapped text) n ∧
      Script.project choice n = some (.atom text (.string (lit "use strict"))) ∧
      hasUseStrictDirective n = false ∧ ValidExpressions {} false true n := by
  intro text
  have doc : Parser.document choice text = some (.atom text (.string (lit "use strict"))) := rfl
  obtain ⟨_,n,_,_,parsed,_,project,_,cert⟩ := certified_document doc
  exact ⟨n,parsed,project,cert.sloppy,cert.valid⟩

theorem literal_boundaries (choice : NumericText.Choice) :
    let text := lit " [ -0, \"\\ud800\", \"super\", \"/(/u\" ] "
    ∃ n, ASI.RefinedText {} .Script [] (Script.wrapped text) n ∧
      normalizeEquivalentCovers n = n ∧ fullyRefined n = true ∧
      ValidExpressions {} false true n := by
  intro text
  have doc : Parser.document choice text =
      some (.array [.atom (lit "-0") (.number .negZero),
        .atom (lit "\"\\ud800\"") (.string ⟨[0xd800],by decide⟩),
        .atom (lit "\"super\"") (.string (lit "super")),
        .atom (lit "\"/(/u\"") (.string (lit "/(/u"))]) := rfl
  obtain ⟨_,n,_,_,parsed,_,_,_,cert⟩ := certified_document doc
  exact ⟨n,parsed,cert.stable,cert.refined,cert.valid⟩

end Checks.JSONScriptEarly

import Ecma262.Grammar.JSONScript.Early

namespace Checks.JSONScriptSource
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- The same refined Script passes all source checks. The checks concern
syntactic occurrences, even when a keyword appears as a key or value. -/
theorem keywords_are_data (choice : NumericText.Choice) :
    let text := lit "{\"super\":\"new.target\",\"#x\":\"using\",\"break\":\"use strict\"}"
    let tree := Tree.object [
      (lit "super",.atom (lit "\"new.target\"") (.string (lit "new.target"))),
      (lit "#x",.atom (lit "\"using\"") (.string (lit "using"))),
      (lit "break",.atom (lit "\"use strict\"") (.string (lit "use strict")))]
    ∃ n, ASI.RefinedText {} .Script [] (Script.wrapped text) n ∧
      Script.project choice n = some tree ∧
      SourceCode.checkMode .script {} n true = .ok () ∧
      containsSymbol n (.terminal "super") = false ∧
      containsNonterminal n .NewTarget = false ∧
      allPrivateIdentifiersValid n [] = true ∧
      hasUseStrictDirective n = false := by
  intro text tree
  have doc : Parser.document choice text = some tree := rfl
  obtain ⟨_,n,_,_,parsed,_,project,script,cert⟩ := certified_document doc
  have safe : safeChild n := by
    cases n <;> cases script <;> rfl
  exact ⟨n,parsed,project,cert.sourceChecked script,cert.source.absent safe (.inl rfl),
    cert.source.absent safe (.inr rfl),cert.source.privateValid [],cert.sloppy⟩

/-- Nested duplicate proto keys are also admitted. The check runs on
the original ordered property definitions, before object construction. -/
theorem nested_duplicate_proto (choice : NumericText.Choice) :
    let text := lit "[{\"__proto__\":[],\"__proto__\":{}}]"
    let tree := Tree.array [.object [(lit "__proto__",.array []),(lit "__proto__",.object [])]]
    ∃ n, ASI.RefinedText {} .Script [] (Script.wrapped text) n ∧
      Script.project choice n = some tree ∧
      SourceCode.checkMode .script {} n true = .ok () ∧
      validStatements {} false false n = .ok () ∧
      SourceCode.checkTopLevel .script n = .ok () := by
  intro text tree
  have doc : Parser.document choice text = some tree := rfl
  obtain ⟨_,n,_,_,parsed,_,project,script,cert⟩ := certified_document doc
  exact ⟨n,parsed,project,cert.sourceChecked script,cert.source.statements cert.stable cert.refined,
    cert.source.topLevel script⟩

/-- The source invariant does not certify arbitrary second statements
or a bare `super` token under a syntactic parent. -/
theorem two_statements (ts : Stream) (ρ : Env) (first second : Node) :
    ¬ SourceOnly (.production .StatementList ts ρ [first,second]) := by
  intro h
  have shape := h.here
  cases first <;> contradiction

theorem bare_super (ts : Stream) (ρ : Env) :
    ¬ SourceOnly (.production .PrimaryExpression ts ρ [.terminal [{text := [115,117,112,101,114]}]]) := by
  intro h
  have bad := h.here
  contradiction

end Checks.JSONScriptSource

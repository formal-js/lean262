import Ecma262.Grammar.JSONReader

namespace Checks.JSONReader
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Grammar Ecma262.Grammar.JSONReader

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- This interface returns a data-level grammar derivation. The span
index is the executable reader's own lossless token stream. -/
def script (choice : NumericText.Choice) (s : JSString)
    (doc : Parser.document choice s = some tree) : Σ tokens, Parse {} .Script [] tokens :=
  let x := (accepted choice s doc).val
  ⟨x.tokens,x.parse⟩

theorem script_exact (choice : NumericText.Choice) (s : JSString)
    (doc : Parser.document choice s = some tree) :
    let parsed := script choice s doc
    rawTokens parsed.1 = Script.wrapped s ∧
      Script.project choice (root parsed.2) = some tree := by
  let x := accepted choice s doc
  exact ⟨x.val.raw,x.val.projections.1.trans (congrArg some x.property)⟩

def exampleText := lit " \r\n{\"__proto__\":[false,-0.0e+2,\"\\u0041\"],\"__proto__\":null}\t"
def expected := Tree.object [
  (lit "__proto__",.array [.atom (lit "false") (.boolean false),
    .atom (lit "-0.0e+2") (.number .negZero),.atom (lit "\"\\u0041\"") (.string (lit "A"))]),
  (lit "__proto__",.atom (lit "null") .null)]

theorem example_result (choice : NumericText.Choice) :
    (JSONReader.read choice exampleText).map Parsed.tree = some expected := by
  rw [read_tree]
  rfl

theorem checked_example (choice : NumericText.Choice) :
    let x := accepted choice exampleText (tree := expected) rfl
    ASI.RefinedText {} .Script [] (Script.wrapped exampleText) x.val.refined ∧
      SourceCode.checkMode .script {} x.val.refined true = .ok () ∧
      Script.project choice x.val.refined = some expected ∧
      x.val.units = exampleText.val := by
  intro x
  exact ⟨x.val.derived,x.val.checked,x.val.projections.2.trans (congrArg some x.property),
    x.val.lossless⟩

/-- A lone high surrogate, a supplementary point, a lone low surrogate,
then an escaped high surrogate. They are not repaired, even in the
presence of surrounding line terminators. -/
def mixed : JSString := ⟨[10,34,0xd800,65,0xd834,0xdd1e,0xdc00,92,117,68,56,48,48,34,13],by decide⟩
def raw : JSString := ⟨[34,0xd800,65,0xd834,0xdd1e,0xdc00,92,117,68,56,48,48,34],by decide⟩
def decoded : JSString := ⟨[0xd800,65,0xd834,0xdd1e,0xdc00,0xd800],by decide⟩

theorem mixed_result (choice : NumericText.Choice) :
    (JSONReader.read choice mixed).map Parsed.tree = some (.atom raw (.string decoded)) := by
  rw [read_tree]
  rfl

theorem units_preserved (choice : NumericText.Choice) :
    ∃ result, readUnits choice mixed.val = some result ∧ result.2.units = mixed.val ∧
      result.2.refined.symbol = some .Script := by
  have doc : Parser.document choice mixed = some (.atom raw (.string decoded)) := rfl
  have valid := (JSONText.exact _ _).mp ⟨_,doc⟩
  have ok := (units_iff choice mixed.val).mpr ⟨mixed.property,(JSONText.text_encoding _).mp valid⟩
  obtain ⟨result,read⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨result,read,preserves_units read,result.2.symbol⟩

theorem malformed (choice : NumericText.Choice) :
    JSONReader.read choice (lit "[1,]") = none ∧
    JSONReader.read choice (lit "01") = none ∧
    JSONReader.read choice (lit "\"\\u12g0\"") = none ∧
    JSONReader.read choice (lit "{\"x\": - 0}") = none :=
  ⟨rfl,rfl,rfl,rfl⟩

end Checks.JSONReader

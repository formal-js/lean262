import Ecma262.Grammar.JSONScript.Refined

namespace Checks.JSONScriptLexical

open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Grammar.ASI

set_option maxRecDepth 8192

/-- Preserve raw source, line breaks around operators and literals,
and the signs of both the mantissa and exponent. -/
def breaks : JSString := lit "[\r\n -0.0e+2,\ttrue,\rnull,\nfalse ]\n"

theorem whitespace_and_signs (choice : NumericText.Choice) :
    ∃ (w : Script.Witness breaks) (new : Node),
      Contextual w ∧ FullyRefines {} (root w.derivation) new ∧
      RefinedText {} .Script [] (Script.wrapped breaks) new ∧
      Script.project choice new = some (.array [
        .atom (lit "-0.0e+2") (.number .negZero), .atom (lit "true") (.boolean true),
        .atom (lit "null") .null, .atom (lit "false") (.boolean false)]) := by
  have doc : Parser.document choice breaks = some (.array [
        .atom (lit "-0.0e+2") (.number .negZero), .atom (lit "true") (.boolean true),
        .atom (lit "null") .null, .atom (lit "false") (.boolean false)]) := rfl
  obtain ⟨w,new,ctx,full,text,_,proj⟩ := refined_document doc
  exact ⟨w,new,ctx,full,text,proj⟩

/-- Template-shaped text inside a StringLiteral cannot open a template.
A raw high surrogate immediately before the quote is kept unpaired. -/
def tricky : JSString :=
  ⟨[34,96,36,123,0xd83d,0xde00,125,96,0xd800,34],by decide⟩

theorem raw_boundary (choice : NumericText.Choice) :
    ∃ (w : Script.Witness tricky) (new : Node),
      rawTokens w.tokens = [40,34,96,36,123,0x1f600,125,96,0xd800,34,41,59] ∧
      RefinedText {} .Script [] (Script.wrapped tricky) new ∧
      Script.project choice new = some (.atom tricky
        (.string ⟨[96,36,123,0xd83d,0xde00,125,96,0xd800],by decide⟩)) := by
  have doc : Parser.document choice tricky = some (.atom tricky
      (.string ⟨[96,36,123,0xd83d,0xde00,125,96,0xd800],by decide⟩)) := rfl
  obtain ⟨w,new,ctx,_,text,_,proj⟩ := refined_document doc
  exact ⟨w,new,ctx.2.2.2,text,proj⟩

theorem all_json_scripts (r : Realm) (s : JSString)
    (json : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ (w : Script.Witness s) (new : Node),
      Contextual w ∧ FullyRefines {} (root w.derivation) new ∧
      RefinedText {} .Script [] (Script.wrapped s) new ∧
      Script.project r.options.roundUp new = Parser.document r.options.roundUp s ∧
      Script.checked r s w = parseJSON r s := by
  obtain ⟨w,new,_,ctx,fully,text,doc,_,project,run⟩ := refined_agreement r s json
  exact ⟨w,new,ctx,fully,text,project.trans doc.symm,run⟩

end Checks.JSONScriptLexical

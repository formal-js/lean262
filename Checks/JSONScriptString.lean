import Ecma262.Grammar.JSONScript.String

namespace Checks.JSONScriptString
open Ecma262 Ecma262.Grammar Ecma262.Grammar.JSONScript

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Start with the actual parser's decoded value and obtain a generated
grammar tree evaluating to that value in either strictness mode. -/
theorem decode_to_literal (c : Config) (tail : Units) (s : JSString)
    (decode : Runtime.JSON.Parser.decodeStringTail tail = some s.val) :
    ∃ p : Parse c .StringLiteral [] (input (Quoted.points (34 :: tail))),
      stringSV (root p) = some s ∧ ∀ strict, validString strict (root p) = true :=
  string_literal_for c (JSONText.decode_sound decode)

def short : Units := [92,34,92,92,92,47,92,98,92,102,92,110,92,114,92,116,34]
def shortSV : JSString := ⟨[34,92,47,8,12,10,13,9],by decide⟩

example (c : Config) :
    ∃ p : Parse c .StringLiteral [] (input (Quoted.points (34 :: short))),
      stringSV (root p) = some shortSV ∧ ∀ strict, validString strict (root p) = true :=
  decode_to_literal c short shortSV (by decide +kernel)

/-- Raw LS/PS, a surrogate pair, a lone trail surrogate, escaped NUL,
an escaped lead surrogate, and a raw lead before the closing quote. -/
def mixed : Units :=
  [0x2028,0x2029,0xD800,0xDC01,0xDFFF,92,117,48,48,48,48,92,117,100,56,65,102,0xD807,34]
def mixedSV : JSString := ⟨[0x2028,0x2029,0xD800,0xDC01,0xDFFF,0,0xD8AF,0xD807],by decide⟩

example (c : Config) :
    ∃ p : Parse c .StringLiteral [] (input (Quoted.points (34 :: mixed))),
      stringSV (root p) = some mixedSV ∧ ∀ strict, validString strict (root p) = true :=
  decode_to_literal c mixed mixedSV (by decide +kernel)

example (c : Config) :
    ∃ p : Parse c .StringLiteral [] (input [34,34]),
      stringSV (root p) = some JSString.empty ∧ ∀ strict, validString strict (root p) = true :=
  string_literal_for c (tail := [34]) (s := JSString.empty) JSONText.Body.close

def pairSource : JSString := ⟨[34,0xD800,0xDC01,34],by decide⟩
def pairSV : JSString := ⟨[0xD800,0xDC01],by decide⟩

theorem pair_syntax : JSONText.Quoted pairSource pairSV :=
  ⟨_,rfl,.plain (by decide) (.plain (by decide) .close)⟩

theorem pair_token (c : Config) (t : Token) (spelling : t.text = [34,0x10001,34] ∨
    t.text = [34,0xD800,0xDC01,34]) :
    ∃ p : Parse c .StringLiteral [] (input t.text),
      stringSV (.token .StringLiteral t [root p]) = some pairSV ∧
      ∀ choice strict, literalValue choice strict (.token .StringLiteral t [root p]) =
        some (.string pairSV) := by
  apply string_witness c t pairSource pairSV pair_syntax
  rcases spelling with h | h <;> rw [h] <;> decide

/-- A candidate lexical derivation cannot consume even one point past
the closing quote, including when another complete literal follows. -/
theorem adjacent (c : Config) (rest : Source)
    (lex : lexical c .StringLiteral (Quoted.points (34 :: short) ++ [34,92,34,34]) rest) :
    rest.length = 4 := by
  have body : JSONText.Body short shortSV.val := JSONText.decode_sound (by decide +kernel)
  have yes := Quoted.lex c body [34,92,34,34]
  have first : ((Quoted.points (34 :: short) ++ [34,92,34,34]).map Fin.val).head? = some 34 :=
    by decide +kernel
  have equal := (Quoted.lexical_end lex first).symm.trans (Quoted.lexical_end yes first)
  simpa using congrArg List.length (Option.some.inj equal)

end Checks.JSONScriptString

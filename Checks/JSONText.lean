import Ecma262.Grammar.JSONText

namespace Checks.JSONText
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser
open Ecma262.Grammar.JSONText
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

theorem malformed_mantissas (choice : NumericText.Choice) :
    document choice (lit "01") = none ∧
    document choice (lit "-.2") = none ∧
    document choice (lit "1.") = none ∧
    document choice (lit "+1") = none ∧
    document choice (lit "1.e1") = none ∧
    document choice (lit "1e-") = none ∧
    document choice (lit "1e+ 2") = none ∧
    document choice (lit "0x1") = none ∧
    document choice (lit "NaN") = none ∧
    document choice (lit "Infinity") = none := by repeat' first | constructor | rfl

theorem signed_zero (choice : NumericText.Choice) :
    document choice (lit "-0.00E+000") =
      some (.atom (lit "-0.00E+000") (.number .negZero)) := by rfl

theorem overflows_are_valid (choice : NumericText.Choice) :
    document choice (lit "1e309") = some (.atom (lit "1e309") (.number (.inf false))) ∧
    document choice (lit "-1e-400") = some (.atom (lit "-1e-400") (.number .negZero)) :=
  ⟨rfl,rfl⟩

theorem numeric_atom {s : JSString} {choice : NumericText.Choice}
    (valid : numberToken (s.val.map Fin.val) = true)
    (read : NumericText.decimalNumber choice (s.val.map Fin.val) = some n) :
    document choice s = some (.atom s (.number n)) := by
  apply (document_tree _ _ _).mpr
  have scan : Scan choice (s.val ++ []) [.literal s (.number n)] :=
    .bare (.number ((number_exact _).mp valid) read) trivial .nil
  exact ⟨_,by simpa using scan,.literal⟩

theorem least_subnormal (choice : NumericText.Choice) :
    document choice (lit "2e-324") = some (.atom (lit "2e-324") (.number .zero)) ∧
    document choice (lit "3e-324") = some (.atom (lit "3e-324") (.number (.finite false 1))) :=
  by
    constructor
    · apply numeric_atom rfl
      change some (NumericText.roundMVResult choice [50] (-324)) = _
      simp [NumericText.roundMVResult]
      decide +kernel
    · apply numeric_atom rfl
      change some (NumericText.roundMVResult choice [51] (-324)) = _
      simp [NumericText.roundMVResult]
      decide +kernel

theorem even_integer_tie (choice : NumericText.Choice) :
    document choice (lit "9007199254740993") =
      some (.atom (lit "9007199254740993") (.number (Number.ofInt 9007199254740992))) := by
  apply numeric_atom rfl
  change some (NumericText.roundMVResult choice
    [57,48,48,55,49,57,57,50,53,52,55,52,48,57,57,51] 0) = _
  simp [NumericText.roundMVResult]
  decide +kernel

theorem adjacent_escapes (choice : NumericText.Choice) :
    document choice (lit "\"\\uD83D\\ude00\\ud800\"") =
      some (.atom (lit "\"\\uD83D\\ude00\\ud800\"")
        (.string ⟨[0xd83d,0xde00,0xd800],by decide⟩)) := by rfl

theorem permitted_raw_unit (choice : NumericText.Choice) (u : Unit16)
    (plain : 32 ≤ u.val ∧ u.val ≠ 34 ∧ u.val ≠ 92) :
    let s : JSString := ⟨[34,u,34],by simp⟩
    document choice s = some (.atom s (.string ⟨[u],by simp⟩)) := by
  intro s
  apply (document_tree _ _ _).mpr
  exact ⟨_,.string (tail := [u,34]) (xs := []) (.plain plain .close) rfl .nil,.literal⟩

theorem raw_surrogate (choice : NumericText.Choice) (u : Unit16)
    (surrogate : 0xd800 ≤ u.val ∧ u.val < 0xe000) :
    let s : JSString := ⟨[34,u,34],by simp⟩
    document choice s = some (.atom s (.string ⟨[u],by simp⟩)) :=
  permitted_raw_unit choice u (by omega)

theorem invalid_escapes (choice : NumericText.Choice) :
    document choice (lit "\"\\u{}\"") = none ∧
    document choice (lit "\"\\uD80\"") = none ∧
    document choice (lit "\"\\uD80G\"") = none ∧
    document choice (lit "\"\\x41\"") = none ∧
    document choice (lit "\"\\v\"") = none ∧
    document choice (lit "\"\\0\"") = none := by repeat' first | constructor | rfl

theorem rejects_trailing_separator : ¬ Text (UTF16.stringToCodePoints (lit "{\"x\":42,}")) :=
  (rejected (fun _ _ => false) _).mp rfl

theorem rejects_vertical_tab : ¬ Text (UTF16.stringToCodePoints ⟨[11,48],by decide⟩) :=
  (rejected (fun _ _ => false) _).mp rfl

theorem duplicate_names :
    Text (UTF16.stringToCodePoints (lit " \t{\"x\":[true],\"x\":null}\n\r")) :=
  (Ecma262.Grammar.JSONText.exact (fun _ _ => false) _).mp
    ⟨.object [(lit "x",.array [.atom (lit "true") (.boolean true)]),
              (lit "x",.atom (lit "null") .null)],rfl⟩

end Checks.JSONText

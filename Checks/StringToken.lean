import Ecma262.Grammar.Chart.Verify
import Ecma262.Grammar.Literal
import Ecma262.Runtime.SourceAgreement.Localization.StringLiteral

namespace Ecma262.Checks.StringToken
open Grammar Chart Runtime.SourceAgreement.Localization

variable {c : Config} {ρ : Env} {args : List Argument} {nt : NT} {src : Source}

/-- Token references supply no arguments, so the enclosing production's
environment affects neither the lexical parse nor its tree. -/
private theorem clear {ts : Stream} (d : D c ρ [.call nt []] ts []) :
    ∃ p : Parse c nt [] ts, d.forest = [root p] := by
  have one {ys} (p : Parse c nt [] ys) : p.forest = [root p] := by
    cases p with
    | call _ _ _ _ done => cases done; simp [Derivation.forest,root]
  cases d with
  | call m active sub check done =>
    cases done
    refine ⟨.call m active sub check .done,?_⟩
    rw [← one]
    rfl

/-- The optimized token and *any* successful general lexical derivation
have exactly the same full lexical forest, not just the same endpoint. -/
theorem identical (d e : D c ρ [.call nt args] (input src) [])
    (hit : StringToken.derive c ρ args nt src = some d) : d.forest = e.forest := by
  obtain ⟨rfl,rfl⟩ := StringToken.only hit
  obtain ⟨p,eq⟩ := clear d
  obtain ⟨q,eq'⟩ := clear e
  have same : root p = root q := by
    apply Classical.byContradiction
    intro ne
    exact Quoted.Fixed.noFork (Quoted.stringLiteral c) src ⟨p,q,ne⟩
  rw [eq,eq',same]

theorem value (t : Token) (d e : D c ρ [.call nt args] (input t.text) [])
    (hit : StringToken.derive c ρ args nt t.text = some d)
    (choice : NumericText.Choice) (strict : Bool) :
    literalValue choice strict (.token nt t d.forest) =
      literalValue choice strict (.token nt t e.forest) := by
  rw [identical d e hit]

private def quick (src : Source) : Bool :=
  (StringToken.derive {} (fun _ => false) [] .StringLiteral src).isSome

example : quick [39,39] = true := by decide +kernel
example : quick [34,39,92,34,92,110,34] = true := by decide +kernel
example : quick [39,97,92,10,98,39] = true := by decide +kernel
example : quick [34,97,92,13,10,98,34] = true := by decide +kernel
example : quick [34,8232,92,8233,34] = true := by decide +kernel
example : quick [39,55296,39] = true := by decide +kernel
example : quick [39,97,34] = false := by decide +kernel
example : quick [39,39,97,39] = false := by decide +kernel
example : quick [39,92,39] = false := by decide +kernel
example : quick [39,10,39] = false := by decide +kernel
example : quick [39,92,120,52,49,39] = true := by decide +kernel

private def escape (ds : Source) (strict : Bool := false) : Option Units := do
  let d ← StringToken.derive {} (fun _ => false) [] .StringLiteral (39 :: 92 :: ds ++ [39])
  let [tree] := d.forest | none
  guard (validString strict tree)
  stringUnits tree

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Both forms of CharacterEscapeSequence and the lookahead on the null escape.
example : escape [97] = some [97] := by decide +kernel
example : escape [110] = some [10] := by decide +kernel
example : escape [48] true = some [0] := by decide +kernel
example : escape [48,56] = some [0,56] := by decide +kernel
example : escape [48,56] true = none := by decide +kernel
-- The high octal first digit limits width to two digits even before another octal digit.
example : escape [49] = some [1] := by decide +kernel
example : escape [50,51] = some [19] := by decide +kernel
example : escape [51,55,55] = some [255] := by decide +kernel
example : escape [52,48,55] = some [32,55] := by decide +kernel
example : escape [55,48] true = none := by decide +kernel
example : escape [56] = some [56] := by decide +kernel
example : escape [57] true = none := by decide +kernel
-- An isolated CR and a CRLF continuation leave the same cooked suffix.
example : escape [13,97] = some [97] := by decide +kernel
example : escape [13,10,97] = some [97] := by decide +kernel
example : escape [120,52,49] = some [65] := by decide +kernel
example : escape [117,68,56,48,48] = some [55296] := by decide +kernel
example : escape [117,123,49,48,102,102,102,102,125] = some [56319,57343] := by decide +kernel
example : escape [117,123,48,48,48,48,48,48,52,49,125] = some [65] := by decide +kernel
example : quick [39,92,117,123,49,49,48,48,48,48,125,39] = false := by decide +kernel
example : quick [39,92,117,123,125,39] = false := by decide +kernel
example : quick [39,92,117,123,52,95,49,125,39] = false := by decide +kernel
example : quick [39,92,117,52,52,52,39] = false := by decide +kernel
example : quick [39,92,120,52,39] = false := by decide +kernel

end Ecma262.Checks.StringToken

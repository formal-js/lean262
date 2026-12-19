module

public import Ecma262.Runtime.ComparisonAudit.Compiler
public import Ecma262.Grammar.IdentifierNames

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open Grammar IdentifierNames

/-- Keep the raw input, decoded source characters, and UTF-16 String
length separate. A Unicode escape contributes its decoded code point,
and a supplementary code point takes two of the available units. -/
def privateUnits (ps : Source) : Units := 35 :: ps.flatMap UTF16.encode

def privateCheck (strict mod json : Bool) (n : Node) :=
  ExpressionErrors.checkPrimary strict mod json n

def TokenResult (r : Realm) (cfg : Config) (strict mod json : Bool)
    (n : Node) (ps : Source) : Prop :=
  (¬ Allowed ps →
    privateCheck strict mod json n = .error .syntaxError ∧
    Syntax.token r cfg .PrivateIdentifier n = .error .syntaxError) ∧
  (Allowed ps → 2^53 ≤ (privateUnits ps).length →
    privateCheck strict mod json n = .error .stringLimit ∧
    Syntax.token r cfg .PrivateIdentifier n = .error .stringLimit ∧
    ¬∃ s : JSString, s.val = privateUnits ps) ∧
  (Allowed ps → ∀ small : (privateUnits ps).length < 2^53,
    privateCheck strict mod json n = .ok () ∧
    identifierStringValue n = some ⟨privateUnits ps,small⟩ ∧
    Syntax.token r cfg .PrivateIdentifier n = .ok (.name ⟨privateUnits ps,small⟩ true))

/-- A lexical derivation determines all three outcomes. The diagnostic
for a required String outside the language value domain supplies no
early Syntax Error and no truncated spelling. -/
theorem private_outcomes (r : Realm) (cfg : Config) (strict mod json : Bool)
    (tok : Token) {c : Config} {xs : Source} (d : Parse c .PrivateIdentifier [] (input xs)) :
    ∃ (ys ps : Source) (name : Parse c .IdentifierName [] (input ys)),
      xs = 35 :: ys ∧ Decodes c (root name) ps ∧
      TokenResult r cfg strict mod json (.token .PrivateIdentifier tok [root d]) ps := by
  obtain ⟨ys,name,shape,eq⟩ := private_name d
  obtain ⟨ps,decoded⟩ := decoded name
  refine ⟨ys,ps,name,shape,decoded,?_,?_,?_⟩
  · intro bad
    rw [decoded.error.mpr bad] at eq
    simp only [privateCheck,ExpressionErrors.checkPrimary,Ecma262.Grammar.identifierCodePoints_private,eq,Syntax.token]
    exact ⟨rfl,rfl⟩
  · intro valid large
    rw [(decoded.result ps).mpr ⟨rfl,valid⟩] at eq
    have none : fromUnits ((35 :: ps).flatMap UTF16.encode) = none := by
      change fromUnits (privateUnits ps) = none
      exact dite_eq_right (Nat.not_lt.mpr large)
    refine ⟨?_,?_,?_⟩
    · simp only [privateCheck,ExpressionErrors.checkPrimary,Ecma262.Grammar.identifierCodePoints_private,eq,Option.map_some,none]
      rfl
    · simp only [Syntax.token,Ecma262.Grammar.identifierCodePoints_private,eq,Option.map_some,none]
      rfl
    · rintro ⟨s,h⟩
      exact Nat.not_lt.mpr large (h ▸ s.property)
  · intro valid small
    rw [(decoded.result ps).mpr ⟨rfl,valid⟩] at eq
    have someVal : fromUnits ((35 :: ps).flatMap UTF16.encode) =
        some ⟨privateUnits ps,small⟩ := dite_eq_left small
    have spelled : identifierStringValue (.token .PrivateIdentifier tok [root d]) =
        some ⟨privateUnits ps,small⟩ := by
      simp only [identifierStringValue,Ecma262.Grammar.identifierCodePoints_private,eq,Option.map_some]
      exact someVal
    refine ⟨?_,spelled,private_token r cfg _ _ spelled⟩
    simp only [privateCheck,ExpressionErrors.checkPrimary,Ecma262.Grammar.identifierCodePoints_private,eq,Option.map_some,someVal]
    rfl

end Ecma262.Runtime.ComparisonAudit

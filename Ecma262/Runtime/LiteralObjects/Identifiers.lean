module

public import Ecma262.Runtime.LiteralObjects.Names

@[expose] public section

namespace Ecma262.Runtime.LiteralObjects.Names
open Grammar

variable {tree : Node} {points : List CodePoint}

theorem invalid_identifier (r : Realm) (c : Config) (bad : identifierCodePoints tree = none) :
    Syntax.token r c .IdentifierName tree = .error .syntaxError := by
  rw [Syntax.token,bad]
  rfl

theorem identifier_token (r : Realm) (c : Config) (ok : identifierCodePoints tree = some points) :
    Syntax.token r c .IdentifierName tree = .ok (Syntax.publicName (points.flatMap UTF16.encode)) := by
  rw [Syntax.token,ok]
  rfl

theorem identifier_available (r : Realm) (c : Config) {s : JSString}
    (ok : identifierStringValue tree = some s) :
    Syntax.token r c .IdentifierName tree = .ok (.name s false) := by
  cases dec : identifierCodePoints tree with
  | none => simp [identifierStringValue,dec] at ok
  | some ps =>
    rw [identifier_token r c dec]
    rw [identifierStringValue,dec] at ok
    change fromUnits (ps.flatMap UTF16.encode) = some s at ok
    unfold fromUnits at ok
    split at ok
    · rename_i small
      rw [Syntax.publicName,dite_eq_left small,Option.some.inj ok]
    · contradiction

theorem identifier_oversized (r : Realm) (c : Config) (ok : identifierCodePoints tree = some points)
    (large : 2^53 ≤ (points.flatMap UTF16.encode).length) :
    Syntax.token r c .IdentifierName tree = .ok (.oversizedName (points.flatMap UTF16.encode) large) := by
  rw [identifier_token r c ok]
  rw [Syntax.publicName,dite_eq_right (Nat.not_lt.mpr large)]

theorem literal_identifier (u : Units) :
    literalPropertyName [Syntax.publicName u] = .ok (decodedName u) := by
  unfold Syntax.publicName decodedName fromUnits
  split <;> rfl

theorem identifier_prop (r : Realm) (t : Token) (env : Env) {ns : List Node}
    (ok : identifierCodePoints (.token .IdentifierName t ns) = some points) :
    propName r (.production .LiteralPropertyName [t] env [.token .IdentifierName t ns]) =
      match fromUnits (points.flatMap UTF16.encode) with
      | some s => Program.done (some s)
      | none => required none := by
  change (do
    let some s := identifierStringValue (.token .IdentifierName t ns) | required none
    return some s) = _
  have val : identifierStringValue (.token .IdentifierName t ns) =
      fromUnits (points.flatMap UTF16.encode) := by rw [identifierStringValue,ok]; rfl
  rw [val]
  cases fromUnits (points.flatMap UTF16.encode) <;> rfl

theorem identifier_agreement (t : Token) (span : Grammar.Stream) (env : Env) (rhs : Node)
    {ns : List Node} (ok : identifierCodePoints (.token .IdentifierName t ns) = some points)
    (expr : IR.Code) :
    ExpressionErrors.protoDefinition (colon (.token .IdentifierName t ns) span env rhs) =
      .ok (staticProtoSetter (.pair (decodedName (points.flatMap UTF16.encode)) expr)) := by
  rw [static_pair]
  change (do
    let some ps := identifierCodePoints (.token .IdentifierName t ns) | throw ModuleSyntaxError.syntaxError
    return ps.flatMap UTF16.encode == (lit "__proto__").val : ModuleResult Bool) = _
  rw [ok]
  rfl

end Ecma262.Runtime.LiteralObjects.Names

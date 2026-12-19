module

public import Ecma262.Runtime.LiteralObjects.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralObjects.Names
open Grammar

theorem omit_large (left right : List IR.Property) (json : Bool)
    (expr : IR.Code) {u : Units} (large : 2^53 ≤ u.length) :
    duplicateProto (left ++ .pair (decodedName u) expr :: right) json =
      duplicateProto (left ++ right) json := by
  rw [too_large large]
  simp [duplicateProto,List.filter_append,staticProtoSetter]

/-- Agreement at each entry suffices even when the syntax list mixes
literal names with computed properties, methods, spreads and shorthands. -/
inductive Aligned : List Node → List IR.Property → Prop where
  | nil : Aligned [] []
  | cons {n item ns xs} (head : ExpressionErrors.protoDefinition n = .ok (staticProtoSetter item))
      (tail : Aligned ns xs) : Aligned (n :: ns) (item :: xs)

private def check (initial : Bool) (nodes : List Node) : ModuleResult Unit := do
  let mut seen := initial
  for definition in nodes do
    if ← ExpressionErrors.protoDefinition definition then
      if seen then throw .syntaxError
      seen := true

private theorem count {nodes : List Node} {items : List IR.Property}
    (ok : Aligned nodes items) (seen : Bool) :
    check seen nodes = if (items.filter staticProtoSetter).length + seen.toNat > 1 then
      .error .syntaxError else .ok () := by
  induction ok generalizing seen with
  | nil => cases seen <;> rfl
  | @cons n item ns xs h _ ih =>
    unfold check
    simp only [List.forIn_cons,h,List.filter_cons]
    cases hp : staticProtoSetter item with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ih seen
    | true =>
      simp only [↓reduceIte,List.length_cons]
      cases seen with
      | false => exact ih true
      | true =>
        rw [ite_eq_left (by simp)]
        rfl

theorem duplicate_agreement {tree : Node} {items : List IR.Property}
    (ok : Aligned (propertyDefinitionNodes tree) items) (json : Bool) :
    ExpressionErrors.checkObjectLiteral json tree =
      if duplicateProto items json then .error .syntaxError else .ok () := by
  cases json with
  | true => rfl
  | false =>
    change check false (propertyDefinitionNodes tree) = _
    rw [count ok]
    simp [duplicateProto]

end Ecma262.Runtime.LiteralObjects.Names

module

public import Ecma262.Runtime.ObjectLiteralAudit.Compiler
public import Ecma262.Runtime.LiteralObjects.Duplicates
public import Ecma262.Runtime.LiteralObjects.Identifiers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open Grammar LiteralObjects LiteralObjects.Names
open ExpressionErrors (checkPrimary checkObjectLiteral protoDefinition)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The induction hypothesis on a property-name translation records the
actual decoded characters. Arbitrary grammar environments, spans and
colon trivia are retained. No fixed token spelling for __proto__ is
assumed. -/
inductive Origin (r : Realm) : Node → IR.PropName → Prop
  | identifier (valid : identifierCodePoints (.token .IdentifierName t ns) = some ps) :
      Origin r (.production .PropertyName a ρ
        [.production .LiteralPropertyName b σ [.token .IdentifierName t ns]])
        (decoded (ps.flatMap UTF16.encode))
  | quoted (valid : stringUnits tree = some u) :
      Origin r (.production .PropertyName a ρ
        [.production .LiteralPropertyName b σ [.token .StringLiteral t [tree]]])
        (decoded u)
  | number (valid : numericValue r.options.roundUp tree = some (.number x)) :
      Origin r (.production .PropertyName a ρ
        [.production .LiteralPropertyName b σ [.token .NumericLiteral t [tree]]])
        (.numeric (.number x))
  | decimal (digits : Syntax.decimalDigits (.token .NumericLiteral t [tree]) = some ds) :
      Origin r (.production .PropertyName a ρ
        [.production .LiteralPropertyName b σ [.token .NumericLiteral t [tree]]])
        (.decimal ds)
  | bigint (valid : numericValue r.options.roundUp tree = some (.bigint x)) :
      Origin r (.production .PropertyName a ρ
        [.production .LiteralPropertyName b σ [.token .NumericLiteral t [tree]]])
        (.numeric (.bigint x))
  | computed : Origin r (.production .PropertyName a ρ [.production .ComputedPropertyName b σ ns])
      (.computed expr)

/-- Only direct colon definitions are possible candidates. For other
entries the particular expression or method body cannot affect the test. -/
inductive Entry (r : Realm) : Node → IR.Property → Prop
  | short : Entry r (.production .PropertyDefinition ts ρ
      [.production .IdentifierReference a σ ns]) (shorthand strict u)
  | method : Entry r (.production .PropertyDefinition ts ρ
      [.production .MethodDefinition a σ ns]) (.method tree pname kind)
  | generator : Entry r (.production .PropertyDefinition ts ρ
      [.production .MethodDefinition a σ ns]) (.generatorMethod tree pname)
  | spread : Entry r (.production .PropertyDefinition ts ρ
      [.terminal spreadToken,.production .AssignmentExpression a σ ns]) (.spread expr)
  | pair (source : Origin r keyNode name) :
      Entry r (.production .PropertyDefinition ts ρ [keyNode,.terminal colonToken,rhs])
        (.pair name expr)

inductive SourceList (r : Realm) : Node → List IR.Property → Prop
  | single (item : Entry r n x) :
      SourceList r (.production .PropertyDefinitionList ts ρ [n]) [x]
  | snoc (left : SourceList r l xs) (right : Entry r n x) :
      SourceList r (.production .PropertyDefinitionList ts ρ [l,.terminal commaTs,n]) (xs ++ [x])

variable {r : Realm} {n : Node} {name : IR.PropName} {ts : Stream} {ρ : Env}
    {items : List IR.Property} {x : IR.Property}

theorem decoded_eq (u : Units) : decoded u = decodedName u := by
  unfold decoded decodedName fromUnits
  split <;> rfl

theorem Origin.correct (source : Origin r n name) (colonToken : Stream) (rhs : Node)
    (expr : IR.Code) :
    protoDefinition (.production .PropertyDefinition ts ρ [n,.terminal colonToken,rhs]) =
      .ok (staticProtoSetter (.pair name expr)) := by
  cases source with
  | identifier valid =>
    rw [decoded_eq]
    exact identifier_agreement _ ts ρ rhs valid expr
  | quoted valid =>
    rw [decoded_eq]
    exact agreement _ ts ρ rhs valid expr
  | number | decimal | bigint | computed => rfl

theorem Entry.correct (source : Entry r n x) :
    protoDefinition n = .ok (staticProtoSetter x) := by
  cases source with
  | short => unfold shorthand; split <;> rfl
  | method | generator | spread => rfl
  | pair key => exact key.correct _ _ _

theorem Entry.nodes (source : Entry r n x) : propertyDefinitionNodes n = [n] := by
  cases source <;> rfl


private theorem append_aligned {nodes xs more ys} (p : Aligned nodes xs) (q : Aligned more ys) :
    Aligned (nodes ++ more) (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons head _ ih => exact .cons head ih

theorem SourceList.correct (source : SourceList r n items) :
    Aligned (propertyDefinitionNodes n) items := by
  induction source with
  | single entry =>
    change Aligned (propertyDefinitionNodes _ ++ []) _
    rw [entry.nodes,List.append_nil]
    exact .cons entry.correct .nil
  | snoc left right ih =>
    change Aligned (propertyDefinitionNodes _ ++ ([] ++ (propertyDefinitionNodes _ ++ []))) _
    rw [right.nodes]
    exact append_aligned ih (.cons right.correct .nil)

def objectNodes (openToken closeToken : Token) (list : Node) (trailing : Option Token) :=
  [.terminal [openToken],list] ++ (trailing.toList.map fun t => Node.terminal [t]) ++
    [Node.terminal [closeToken]]

theorem duplicate (source : SourceList r n items) (openToken closeToken : Token)
    (trailing : Option Token) (json : Bool) :
    checkObjectLiteral json (.production .ObjectLiteral ts ρ (objectNodes openToken closeToken n trailing)) =
      if duplicateProto items json then .error .syntaxError else .ok () := by
  apply duplicate_agreement
  cases trailing <;> change Aligned (propertyDefinitionNodes n ++ []) items <;>
    rw [List.append_nil] <;> exact source.correct

theorem cover_rejected (strict moduleGoal json : Bool) (a : Stream) (σ : Env)
    (children : List Node) :
    checkPrimary strict moduleGoal json (.production .PropertyDefinition ts ρ
      [.production .CoverInitializedName a σ children]) = .error .syntaxError := rfl

theorem method_check (strict moduleGoal json : Bool) (a : Stream) (σ : Env)
    (children : List Node) :
    let m := Node.production .MethodDefinition a σ children
    checkPrimary strict moduleGoal json (.production .PropertyDefinition ts ρ [m]) =
      if classHasDirectSuper m || !(privateBoundIdentifiers m).isEmpty
      then .error .syntaxError else .ok () := by
  intro m
  change (if classHasDirectSuper m || !(privateBoundIdentifiers m).isEmpty then
    throw ModuleSyntaxError.syntaxError else pure ()) = _
  split <;> rfl


end Ecma262.Runtime.ObjectLiteralAudit

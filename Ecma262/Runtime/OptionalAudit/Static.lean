module

public import Ecma262.Runtime.OptionalAudit.Grammar
public import Ecma262.Grammar.Contains

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OptionalAudit
open Grammar ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
  {lead chainNode : Node} {ts : Stream} {ρ : Env} {code : Code}
  (base last : Node) (strict web : Bool)

theorem contains_first (w : Stream) (tok : Token) (kids : List Node) (sym : GrammarSymbol) :
    containsSymbol (.production .OptionalChain ts ρ
      [.terminal w,.token .IdentifierName tok kids]) sym = false := rfl

theorem contains_more (span dot : Stream) (env : Env) (nodes : List Node) (tok : Token)
    (kids : List Node) (sym : GrammarSymbol) :
    containsSymbol (.production .OptionalChain ts ρ
      [.production .OptionalChain span env nodes,.terminal dot,.token .IdentifierName tok kids])
        sym = containsSymbol (.production .OptionalChain span env nodes) sym := by
  change (_ || false) = _
  simp [Node.symbol,containsSymbol]

private theorem found (o : Option JSString) (names : List JSString) :
    o.any names.contains = true ↔ ∃ n, o = some n ∧ n ∈ names := by
  cases o <;> simp [Option.any]

theorem valid_private_first (w : Stream) (tok : Token) (kids : List Node) (names : List JSString) :
    allPrivateIdentifiersValid (.production .OptionalChain ts ρ
      [.terminal w,.token .PrivateIdentifier tok kids]) names = true ↔
      ∃ name, identifierStringValue (.token .PrivateIdentifier tok kids) = some name ∧
        name ∈ names := by
  change ((identifierStringValue (.token .PrivateIdentifier tok kids)).any names.contains && true) = true ↔ _
  rw [Bool.and_true,found]

theorem valid_private_more (span dot : Stream) (env : Env) (nodes : List Node)
    (tok : Token) (kids : List Node) (names : List JSString) :
    allPrivateIdentifiersValid (.production .OptionalChain ts ρ
      [.production .OptionalChain span env nodes,.terminal dot,.token .PrivateIdentifier tok kids])
      names = true ↔
      (∃ name, identifierStringValue (.token .PrivateIdentifier tok kids) = some name ∧
        name ∈ names) ∧
      allPrivateIdentifiersValid (.production .OptionalChain span env nodes) names = true := by
  change (allPrivateIdentifiersValid (.production .OptionalChain span env nodes) names &&
    (true && ((identifierStringValue (.token .PrivateIdentifier tok kids)).any names.contains
      && true))) = true ↔ _
  simp only [Bool.and_true,Bool.true_and,Bool.and_eq_true,found]
  exact and_comm

def lhs (span : Stream) (env : Env) (base chainNode : Node) : Node :=
  .production .LeftHandSideExpression span env
    [.production .OptionalExpression span env [base,chainNode]]

theorem left_properties :
    assignmentTargetType strict web (lhs ts ρ base last) = .invalid ∧
    isIdentifierRef (lhs ts ρ base last) = false ∧
    isDestructuring (lhs ts ρ base last) = false := ⟨rfl,rfl,rfl⟩

theorem assignment (op : Node) :
    ExpressionErrors.validAssignment strict web (lhs ts ρ base last) op = false := by
  unfold ExpressionErrors.validAssignment
  simp only [show (lhs ts ρ base last).symbol = some .LeftHandSideExpression from rfl,
    (left_properties (ts := ts) (ρ := ρ) base last strict web).1,
    (left_properties (ts := ts) (ρ := ρ) base last strict web).2.2]
  simp only [show (some NT.LeftHandSideExpression == some NT.AssignmentPattern) = false from rfl,
    Bool.false_eq_true,ite_false,Bool.and_false]
  split <;> rfl

theorem invalid_targets (op rhs : Node) (word : Stream) (moduleGoal : Bool) :
    let subject := lhs ts ρ base last
    let check := validExpressionNode strict moduleGoal web
    check (.production .AssignmentExpression ts ρ [subject,op,rhs]) = false ∧
    check (.production .DestructuringAssignmentTarget ts ρ [subject]) = false ∧
    check (.production .UpdateExpression ts ρ [subject,.terminal word]) = false ∧
    check (.production .UpdateExpression ts ρ [.terminal word,
      .production .UnaryExpression ts ρ [.production .UpdateExpression ts ρ [subject]]]) = false :=
  ⟨assignment base last strict web op,rfl,rfl,rfl⟩

theorem invalid_for (before after : List Node) (moduleGoal : Bool) :
    validExpressionNode strict moduleGoal web
      (.production .ForInOfStatement ts ρ (before ++ lhs ts ρ base last :: after)) = false := by
  change List.all (before ++ lhs ts ρ base last :: after) _ = false
  rw [List.all_append,List.all_cons]
  change (_ && (false && _)) = false
  simp

/-- The delete restriction only tests the last suffix, regardless of
private identifiers encountered in earlier links. -/
theorem Generated.privacy (generated : Generated r opts cfg path tail chainNode code) :
    (ExpressionErrors.shape strict web chainNode).restrictedDelete = code.privateRef := by
  cases generated with
  | first _ form | more _ form =>
    cases form <;> first | rfl | unfold publicStep; split <;> rfl

theorem delete (generated : Generated r opts cfg path tail chainNode code) :
    validDeleteOperand strict (lhs ts ρ base chainNode) = (!strict || !code.privateRef) := by
  change (!(ExpressionErrors.shape strict false chainNode).restrictedDelete || !strict) = _
  rw [generated.privacy,Bool.or_comm]

theorem nested_delete (w : Stream) (generated : Generated r opts cfg path tail chainNode code) :
    validDeleteOperand strict (.production .ParenthesizedExpression ts ρ
      [.terminal w,.production .Expression ts ρ [lhs ts ρ base chainNode],.terminal w]) =
      (!strict || !code.privateRef) := by
  exact delete (ts := ts) (ρ := ρ) (chainNode := chainNode) base strict generated

/-- The dispatch layer and grammar agree even when the earlier suffix
was a call and web-compat call targets are enabled. -/
theorem metadata {x : Syntax.Expr} (c : Code) :
    ∃ y : Syntax.Expr, SyntaxCoverage.dispatch r cfg opts tail .OptionalExpression
        [.expr x,c.piece] = .ok (.expr y) ∧
      y.target = .invalid ∧ y.isIdentifierRef = false ∧ y.identifier = none ∧
      y.functionDefinition = false ∧ y.isAnonymousFunctionDefinition = false ∧
      y.privateRef = c.privateRef ∧
      Syntax.prefixExpr cfg .UnaryExpression [100,101,108,101,116,101] y =
        (if cfg.strict && c.privateRef then .error .syntaxError
          else .ok (Syntax.result (.unary .delete y.code))) := by
  refine ⟨{code := .optionalChain x.code c.first c.rest, privateRef := c.privateRef},
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases cfg with
  | mk _ _ strict _ _ _ =>
    cases c with
    | mk _ _ priv => cases strict <;> cases priv <;> rfl

open ReferenceRecords

theorem delete_skipped {δ : Dispatch} {v : Value} (nullish : v = .undefined ∨ v = .null)
    (first : ChainStep) (rest : List ChainStep) :
    run δ (unary r .delete (optionalChain r (.done (.value v)) first rest)) =
      success (.boolean true) := by
  rw [run_unary,value_base,guarded,ite_eq_left nullish,followed_success,unaryAction,
    ReferenceRecords.delete,followed_success]

theorem delete_named {δ : Dispatch} {v : Value} (defined : v ≠ .undefined)
    (nonnull : v ≠ .null) (name : JSString) :
    run δ (unary r .delete (optionalChain r (.done (.value v)) (.named name strict) [])) =
      followed (ReferenceRecords.delete δ r (property v (.string name) none strict))
        (fun ok => success (.boolean ok)) := by
  rw [run_unary,proceed _ _ defined nonnull]
  exact followed_success _ _

end Ecma262.Runtime.OptionalAudit

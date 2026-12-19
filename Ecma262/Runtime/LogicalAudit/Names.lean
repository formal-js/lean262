module

public import Ecma262.Runtime.LogicalAudit.Compiler
public import Ecma262.Runtime.LogicalAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open Grammar ScriptSyntax ReferenceRecords

variable {δ : Dispatch} {r : Realm} {x y : Syntax.Expr} {s : JSString}
  {make : (Key ⊕ PrivateName) → Program Value}

/-- Only identifier targets can contribute a name, even when an
expression has produced a reference to a binding with a string name. -/
theorem no_inference (notIdentifier : x.isIdentifierRef = false) :
    rightValue δ r x y = evaluateValue δ r (y.eval r) := by
  unfold rightValue
  rw [notIdentifier]
  cases y.named r <;> rfl

theorem no_anonymous (ordinary : y.isAnonymousFunctionDefinition = false) :
    rightValue δ r x y = evaluateValue δ r (y.eval r) := by
  unfold IR.Expr.isAnonymousFunctionDefinition at ordinary
  unfold rightValue
  rw [IR.Expr.named,IR.Code.named_none ordinary r]

theorem infer_name (id : x.isIdentifierRef = true) (name : x.identifier = some s)
    (anon : y.named r = some make) :
    rightValue δ r x y = run δ (make (.inl (.str s))) := by
  unfold rightValue
  rw [anon,id,name]

theorem identifier_name (strict : Bool) (anon : y.named r = some make) :
    rightValue δ r (Syntax.identifierExpr strict s.val) y = run δ (make (.inl (.str s))) := by
  simp only [Syntax.identifierExpr,dite_eq_left s.property]
  exact infer_name rfl rfl anon

/-- Decoding uses the actual IdentifierReference points, including
Unicode escapes. The length proof is the StringValue bound. -/
theorem identifier_value {node : Node} {c : Config} {points : List CodePoint}
    (valid : validIdentifier c.strict c.moduleGoal node = true)
    (decoded : identifierCodePoints node = some points)
    (encoded : points.flatMap UTF16.encode = s.val)
    (anon : y.named r = some make) :
    Syntax.identifier c node = .ok (.expression (Syntax.identifierExpr c.strict s.val)) ∧
    rightValue δ r (Syntax.identifierExpr c.strict s.val) y = run δ (make (.inl (.str s))) := by
  refine ⟨?_,identifier_name _ anon⟩
  simp only [Syntax.identifier,valid,decoded,encoded]
  rfl

/-- An oversized identifier cannot reach the point of evaluating or
naming an assignment RHS. The initial Evaluation already lacks a String. -/
theorem oversized {units : Units} (big : 2^53 ≤ units.length)
    (strict : Bool) (op : Logical) :
    let lhs := Syntax.identifierExpr strict units
    run δ (logicalAssign r (lhs.eval r) lhs.assignedName op (y.rhs r)) = unavailable := by
  simp only [Syntax.identifierExpr,dite_eq_right (Nat.not_lt_of_ge big),IR.Expr.eval,IR.Code.denote,
    run_logical,run_missing]
  funext h final out
  simp [followed,unavailable]

/-- Parentheses preserve the target and its Reference Record. They stop
IsIdentifierRef on the left, and preserve NamedEvaluation on the right. -/
def grouped (x : Syntax.Expr) : Syntax.Expr := {x with isIdentifierRef := false}

theorem parentheses (cfg : Config) (legacy tail : Bool) :
    Syntax.production r cfg legacy .ParenthesizedExpression
      [.word [40],.expression x,.word [41]] tail = .ok (.expression (grouped x)) ∧
    (grouped x).target = x.target ∧ (grouped x).eval = x.eval ∧
    rightValue δ r (grouped x) y = evaluateValue δ r (y.eval r) ∧
    rightValue δ r x (grouped y) = rightValue δ r x y :=
  ⟨rfl,rfl,rfl,no_inference rfl,rfl⟩

theorem field (loc : IR.Code) (privateRef : Bool) :
    ∃ field : Syntax.Expr, Syntax.property loc privateRef = .expression field ∧
      field.target = .simple ∧ rightValue δ r field y = evaluateValue δ r (y.eval r) :=
  ⟨{code := loc,target := .simple,privateRef},rfl,rfl,no_inference rfl⟩

/-- These are the expressions constructed by the Script compiler for
ordinary and async functions, arrows and classes. Explicitly bound
functions and classes keep their own names. -/
theorem function_names (id : x.isIdentifierRef = true) (name : x.identifier = some s)
    (tree : OrdinaryFunctionSyntax) (source : Source) (heritage : Option IR.Code)
    (elements : List IR.ClassElement) (flags : SourceFlags) (binding : JSString) :
    let cls := IR.classSyntax r source heritage elements flags
    rightValue δ r x (functionExpression tree none) =
      run δ (instantiateOrdinaryFunctionExpression tree none (some (.inl (.str s)))) ∧
    rightValue δ r x (arrowExpression tree) =
      run δ (instantiateArrowFunctionExpression tree (some (.inl (.str s)))) ∧
    rightValue δ r x (classExpression source heritage elements flags none) =
      run δ (classExpressionEvaluation cls none (some (.inl (.str s)))) ∧
    rightValue δ r x (functionExpression tree (some binding)) =
      evaluateValue δ r ((functionExpression tree (some binding)).eval r) ∧
    rightValue δ r x (classExpression source heritage elements flags (some binding)) =
      evaluateValue δ r ((classExpression source heritage elements flags (some binding)).eval r) := by
  intro cls
  unfold rightValue
  rw [id,name,IR.Expr.named,IR.Expr.named,classExpression_named,classExpression_named]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


/-- Generator expressions are assembled inline in generatorPiece. This
inversion recovers the NamedEvaluation operation from its actual output,
for either value of the async flag. -/
theorem generator_name {cfg : Config} {path : List Nat} {node params body : Node}
    {asyncMode : Bool} {children : List CompilePiece}
    (parsed : GeneratorDefinition.ofNode node =
      .ok ⟨.expression none,asyncMode,params,body⟩)
    (compiled : generatorPiece path cfg node children = .ok (.expr y))
    (id : x.isIdentifierRef = true) (name : x.identifier = some s) :
    ∃ tree : OrdinaryFunctionSyntax, tree.body = body ∧ tree.params = params ∧
      tree.asynchronous = asyncMode ∧ rightValue δ r x y =
        run δ (instantiateGeneratorFunctionExpression tree none (some (.inl (.str s)))) := by
  simp only [generatorPiece,parsed,GeneratorDefinition.isMethod,GeneratorDefinition.binding,
    Option.bind_none,Bool.false_eq_true,ite_false] at compiled
  simp only [Bind.bind,Except.bind] at compiled
  repeat (split at compiled <;> try contradiction)
  cases compiled
  let inner := {cfg with strict := scriptIsStrict body || cfg.strict}
  let tree := OrdinaryFunctionSyntax.mk (sourceText node.span) params body inner.strict
    asyncMode path (.ofConfig inner)
  refine ⟨tree,rfl,rfl,rfl,?_⟩
  unfold rightValue
  rw [id,name]
  rfl

end Ecma262.Runtime.LogicalAudit

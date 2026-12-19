module

public import Ecma262.Runtime.LogicalAudit.References
public import Ecma262.Runtime.LogicalAudit.Identifier

@[expose] public section

namespace Ecma262.Runtime.LogicalAudit
open Grammar ScriptSyntax ReferenceRecords

/-- All successful results of these operations are values. In
particular, wrapping a method reference in a comma or conditional
expression loses its base before an enclosing call can observe it. -/
def asOperand (effect : Effect Value) : Effect Operand := fun h final out =>
  match out with
  | .ok (.value v) => effect h final (.ok v)
  | .ok (.ref _) => False
  | .error err => effect h final (.error err)

theorem value_result (δ : Dispatch) (p : Program Value) :
    run δ (do return .value (← p) : Evaluation) = asOperand (run δ p) := by
  simp only [Bind.bind,pure,run_bind,run_done]
  funext h final out
  rcases out with err|(_|_) <;> simp [asOperand,followed,success]

def Binary.effects (δ : Dispatch) (r : Realm) (x y : Syntax.Expr) : Binary → Effect Value
  | .logic op => branch δ r (x.eval r) op (y.eval r)
  | .store op => LogicalAudit.store δ r x op y
  | .pair => sequence δ r (x.eval r) (y.eval r)

theorem binary_result (δ : Dispatch) (r : Realm) (x y : Syntax.Expr) (b : Binary) :
    run δ ((valueExpr (b.code x y)).eval r) = asOperand (b.effects δ r x y) := by
  rw [Binary.eval_code,value_result]
  cases b <;> simp only [Binary.program,Binary.effects,run_branch,run_store,run_sequence]

/-- The tree may appear at any position in a script. Child premises
supply their translations, including all local early errors. The result
covers every dispatch, initial and final heap and completion. -/
def CompilesTo (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
    (tree : Node) (effect : Dispatch → Effect Value) : Prop :=
  ∃ result : Syntax.Expr, compile r opts tree path cfg tail = .ok (.expr result) ∧
    result.target = .invalid ∧ result.isIdentifierRef = false ∧
    result.isAnonymousFunctionDefinition = false ∧
    ∀ δ h final out, Runs δ h (result.eval r) final out ↔ asOperand (effect δ) h final out

def Binary.targetOK (strict web : Bool) (lhs : Node) : Binary → Prop
  | .store _ => assignmentTargetType strict web lhs = .simple
  | _ => True

/-- For each derivation of the two-operand productions of §§13.13,
13.15 (logical assignments), and 13.16, extract the two actual subtrees
and identify the program emitted by the script compiler. -/
theorem binary_derivation {c : Config} {ρ : Env} {span rest : Stream} {b : Binary}
    (d : Derivation c (productions c) ρ b.rule.rhs (span ++ rest) rest) :
    ∃ lhs rhs op, d.forest = [lhs,.terminal op,rhs] ∧ spelling op = b.text ∧
      lhs.symbol = some b.left ∧ rhs.symbol = some b.right ∧
      ∀ (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
        (x y : Syntax.Expr),
      b.targetOK cfg.strict (r.browser || opts.legacyCallTargets) lhs →
      compile r opts lhs (0::path) cfg false = .ok (.expr x) →
      compile r opts rhs (2::path) cfg (b.tailRight tail) = .ok (.expr y) →
      b.allowed x = true →
      CompilesTo r opts cfg path tail (.production b.goal span ρ d.forest)
        (fun δ => b.effects δ r x y) := by
  obtain ⟨lhs,rhs,op,forest,word,left,right⟩ := Binary.forest d
  refine ⟨lhs,rhs,op,forest,word,left,right,?_⟩
  intro r opts cfg path tail x y target first last allowed
  have valid : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production b.goal span ρ [lhs,.terminal op,rhs]) = true := by
    rcases b with (_|_|_)|l|_ <;> try rfl
    rw [Binary.goal,logical_target word left]
    exact beq_iff_eq.mpr target
  refine ⟨valueExpr (b.code x y),?_,rfl,rfl,by cases b <;> rfl,?_⟩
  · rw [forest,compile_binary word valid first last,allowed]
    rfl
  · intro δ h final out
    change run δ _ h final out ↔ _
    rw [binary_result]

/-- The test cannot be a tail call. Either arm can inherit the enclosing
tail position. Evaluation obtains the chosen value via GetValue. -/
theorem conditional_derivation {c : Config} {ρ : Env} {span rest : Stream}
    (d : Derivation c (productions c) ρ conditionalRule.rhs (span ++ rest) rest) :
    ∃ test yes no q s, d.forest = [test,.terminal q,yes,.terminal s,no] ∧
      spelling q = [63] ∧ spelling s = [58] ∧ test.symbol = some .ShortCircuitExpression ∧
      yes.symbol = some .AssignmentExpression ∧ no.symbol = some .AssignmentExpression ∧
      ∀ (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
        (x y z : Syntax.Expr),
      compile r opts test (0::path) cfg false = .ok (.expr x) →
      compile r opts yes (2::path) cfg tail = .ok (.expr y) →
      compile r opts no (4::path) cfg tail = .ok (.expr z) →
      CompilesTo r opts cfg path tail (.production .ConditionalExpression span ρ d.forest)
        (fun δ => select δ r (x.eval r) (y.eval r) (z.eval r)) := by
  obtain ⟨test,yes,no,q,s,forest,qm,colon,a,b,c⟩ := conditional_forest d
  refine ⟨test,yes,no,q,s,forest,qm,colon,a,b,c,?_⟩
  intro r opts cfg path tail x y z first second third
  refine ⟨valueExpr (.conditional x.code y.code z.code),?_,rfl,rfl,rfl,?_⟩
  · rw [forest]
    exact compile_conditional qm colon first second third
  · intro δ h final out
    change run δ (do return .value (← conditional r (x.eval r) (y.eval r) (z.eval r)) : Evaluation)
      h final out ↔ _
    rw [value_result,run_select]

end Ecma262.Runtime.LogicalAudit

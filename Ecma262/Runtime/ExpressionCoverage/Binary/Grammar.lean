module

public import Ecma262.Runtime.ExpressionCoverage.Typed

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Binary
open Grammar SourceAgreement.Localization Layouts StatementAudit StatementAudit.Bindings
open SyntaxCoverage (binaryLevels)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {x : Node}

/-- The operand categories not themselves handled by the binary
precedence grammar. -/
def boundary := [NT.UnaryExpression,.UpdateExpression,.AssignmentExpression]
def levels := binaryLevels ++ boundary

def infixWord (word : List Nat) :=
  word == [44] || (Syntax.binaryOp word).isSome || (Syntax.comparison word).isSome ||
    (Syntax.logical word).isSome

def rowOK (k : NT) : List Atom → Bool
  | [.call a _] => levels.contains a && a != .CoalesceExpressionHead &&
      (ExpressionErrors.chain k || k == .CoalesceExpressionHead)
  | [.call a _,.word w,.call b _] => levels.contains a && levels.contains b && infixWord w
  | [.call a _,.call op _,.call b _] =>
      levels.contains a && levels.contains b && op == .MultiplicativeOperator
  | [.token key _,.word w,.call b _] =>
      key == .PrivateIdentifier && w == [105,110] && levels.contains b
  | [.call a _,.word w,.call b _,.word u,.call d _] =>
      levels.contains a && levels.contains b && levels.contains d && w == [63] && u == [58]
  | _ => false

theorem checked (c : Config) (m : k ∈ binaryLevels) : (rows c k).all (rowOK k) = true := by
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ binaryLevels) :
    ∃ atoms, rowOK k atoms = true ∧ Row ctx.grammar atoms xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    refine ⟨row,List.all_eq_true.mp (checked _ m) _ mem,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact project f (StatementAudit.unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact project f below _
    | assignment _ _ context =>
      simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem valid_child (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ binaryLevels)
    (mem : x ∈ xs) : Valid ctx x := by
  apply v.child mem
  intro rest
  simp only [binaryLevels,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

end Ecma262.Runtime.ExpressionCoverage.Binary

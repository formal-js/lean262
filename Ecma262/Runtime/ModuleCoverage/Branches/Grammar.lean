module

public import Ecma262.Runtime.ModuleCoverage.Simple
public import Ecma262.Runtime.StatementAudit.Conditional.Compiler

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Branches
open Grammar ASI SourceCode AnnexC ScriptSyntax ExportAudit
open StatementAudit (simpleKinds)
open StatementAudit.Conditional (one two lowered)
open ExpressionCoverage (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def leaves (k : NT) := simpleKinds.contains k || k == .VariableStatement

/-- Recurse into the arms only. The guard, statement expressions and
initializers have their own coverage proof at their actual module paths. -/
def arm : Node → Bool
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,left]] => arm left
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,left,.terminal _,right]] =>
    arm left && arm right
  | .production .Statement _ _ [.production k ..] => leaves k
  | _ => false

def supported : Node → Bool
  | .production .StatementListItem _ _
      [stmt@(.production .Statement _ _ [.production .IfStatement ..])] => arm stmt
  | _ => false

inductive Arm : Node → Prop where
  | leaf (kind : k ∈ simpleKinds ∨ k = .VariableStatement) :
      Arm (.production .Statement vs τ [.production k ts ρ xs])
  | single (yes : Arm x) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (one kw lp (.production .Expression us σ ys) rp x)])
  | double (yes : Arm x) (no : Arm y) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (two kw lp (.production .Expression us σ ys) rp x sep y)])

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {a : Article} {articles : List Article} {i : Nat} {path : List Nat}
    {k : NT} {ts us vs kw lp rp sep : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}

theorem Arm.tag (p : Arm x) : x.symbol = some .Statement := by cases p <;> rfl

theorem arm_of_test {x : Node} (test : arm x = true) : Arm x := by
  rw [arm.eq_def] at test
  split at test
  · exact .single (arm_of_test test)
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    exact .double (arm_of_test a) (arm_of_test b)
  · exact .leaf (by simpa [leaves] using test)
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp <;> omega

/-- The shape of each selected leaf comes from its original grammar
derivation, including any virtual semicolon after span restoration. -/
theorem simple (p : StatementAudit.Bindings.Retained c k (.production k ts ρ xs))
    (kind : k ∈ simpleKinds) : StatementAudit.Simple k xs := by
  generalize eq : Node.production k ts ρ xs = x at p
  cases p with
  | @make env part rest raw refined lic step mask =>
    have form := StatementAudit.Simple.raw kind lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact form.restore mask (LegacyAudit.production k part ρ _ mask).symm
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact (form.refined below).restore mask (LegacyAudit.production k part ρ _ mask).symm
    | assignment _ _ context =>
      simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => simp [simpleKinds] at kind

end Ecma262.Runtime.ModuleCoverage.Branches

module

public import Ecma262.Runtime.ModuleCoverage.Simple.Compiler

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Simple
open Grammar ScriptSyntax SourceCode AnnexC ExportAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {c : Config}
    {a : Article} {articles : List Article} {i : Nat}

def includes (check : Node → Bool) : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _
      [s@(.production k ..)]] => StatementAudit.simpleKinds.contains k && check s
  | _ => false

/-- Only the simple ordinary statement cases. No expression or
statement translation obligation appears in the hypotheses. -/
theorem ready_if (check : Node → Bool) (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (sufficient : ∀ x, ExpressionCoverage.Within n x → check x = true → Operands.Supply r opts x)
    (test : includes check a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,position⟩ := Expressions.at_item doc member
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    have chain := ordinary ok doc member
    simp only [Article.node,includes] at test
    split at test
    · rename_i k ts ρ xs eq
      cases eq
      have pass := Bool.and_eq_true_iff.mp test
      obtain ⟨act,_,code⟩ := compiled ok position chain (List.contains_iff_mem.mp pass.1)
        (sufficient _ ⟨_,ExpressionCoverage.occurrence_append position (show occurrence _ [0,0] = some (.production k ts ρ xs) from rfl)⟩ pass.2) i
      exact ⟨⟨_,_,_,rfl⟩,_,code,rfl,rfl⟩
    · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (test : supported a.node = true) : Ready r opts i a :=
  ready_if ExpressionCoverage.core ok doc member (fun _ _ clean _ sub =>
    ExpressionCoverage.core_solved (ExpressionCoverage.core_down clean sub) _) test

theorem ready_with (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n)
    (test : includes (fun _ => true) a.node = true) : Ready r opts i a :=
  ready_if _ ok doc member (fun _ loc _ _ sub => supply _ (loc.trans sub)) test

/-- The three families can occur in any order in a single module. -/
def Covered (n : Node) :=
  ∀ x ∈ ModuleBody.items n, (supported x || Expressions.supported x) = true

theorem other_ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (other : Expressions.supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,_⟩ := Expressions.at_item doc member
  cases item with
  | ordinary => contradiction
  | imported => trivial
  | exported decl =>
    cases decl with
    | fromModule | withAttributes | localList => trivial
    | direct tag | defaultDeclaration tag => rcases tag with rfl|rfl <;> contradiction
    | defaultExpression =>
      obtain ⟨_,e,code,_⟩ := Expressions.default_item ok doc member other
      exact ⟨e,code⟩

theorem every (ok : Accepted .module (sourceFeatures r opts) src n)
    (test : Covered n) : localSupport r opts n := by
  intro articles doc a i member
  have mem : a ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  have check := test _ (doc.items.symm ▸ List.mem_map_of_mem mem)
  rcases Bool.or_eq_true_iff.mp check with stmt|other
  · exact ready ok doc member stmt
  · exact other_ready ok doc member other

end Ecma262.Runtime.ModuleCoverage.Simple

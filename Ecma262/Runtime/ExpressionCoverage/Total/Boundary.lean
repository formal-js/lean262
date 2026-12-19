module

public import Ecma262.Runtime.ExpressionCoverage.Total.Allowed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)

/-- Backwards closure of StatementListItem through calls, stopping at
function bodies and class static initialization bodies. -/
def outside : NT → Bool
  | .StatementListItem | .ModuleItem | .StatementList | .Block | .ClassStaticBlockStatementList
  | .ScriptBody | .FunctionStatementList | .CaseClause | .ModuleItemList | .DefaultClause
  | .Finally | .TryStatement | .Script | .BlockStatement | .CaseBlock | .CaseClauses
  | .Catch | .ModuleBody | .Module | .SwitchStatement | .Statement | .WhileStatement
  | .ForInOfStatement | .IfStatement | .ForStatement | .LabelledItem | .BreakableStatement
  | .WithStatement | .DoWhileStatement | .LabelledStatement | .IterationStatement => false
  | _ => true

def detached (x : Node) := x.symbol.all outside

private def direct : Atom → Bool
  | .call k _ | .token k _ => outside k
  | .opt a => direct a
  | _ => true

set_option maxHeartbeats 10000000 in
theorem isolated (c : Config) (k : NT) (ok : outside k = true)
    (a : k ≠ .FunctionBody) (b : k ≠ .ClassStaticBlockBody) :
    (productions c k).all (fun r => r.rhs.all direct) = true := by
  cases k <;> first | contradiction | rfl | (rw [productions]; split <;> rfl)

private theorem forest (d : Derivation c (productions c) ρ rhs ts us)
    (ok : rhs.all direct = true) : d.forest.all detached = true := by
  induction d with
  | done => rfl
  | call _ _ _ _ _ _ ih | token _ _ _ ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨pair.1,ih pair.2⟩
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨rfl,ih (Bool.and_eq_true_iff.mp ok).2⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | take _ ih => exact ih ok


private theorem children {xs ys : List Node} (r : RefinesChildren c xs ys) (ok : xs.all detached = true) :
    ys.all detached = true := by
  cases r with
  | nil => rfl
  | cons s rest =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨by unfold detached; rw [← s.symbol]; exact a,children rest b⟩

private theorem goal (p : Parse c k args ts) (sub : Refines c (Grammar.root p) x)
    (ok : outside k = true) : detached x = true := by
  unfold detached;rw [← sub.symbol]
  cases p with
  | call _ _ _ _ last => cases last; exact ok

private theorem refined (r : Refines c (.production k ts ρ xs) y)
    (ok : xs.all detached = true) : y.children.all detached = true := by
  cases r with
  | unchanged => exact ok
  | production step => exact children step ok
  | grouping _ _ p sub | callMember _ _ p sub | arrow _ _ p sub | awaitExpression _ _ p sub =>
    exact Bool.and_eq_true_iff.mpr ⟨goal p sub rfl,rfl⟩
  | asyncArrow _ _ _ p sub last =>
    obtain ⟨_,ab⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨goal p sub rfl,Bool.and_eq_true_iff.mpr ⟨a,
      Bool.and_eq_true_iff.mpr ⟨by unfold detached;rw [← last.symbol]; exact (Bool.and_eq_true_iff.mp b).1,rfl⟩⟩⟩
  | awaitUsing _ _ p last =>
    obtain ⟨_,ab⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨goal p .unchanged rfl,Bool.and_eq_true_iff.mpr
      ⟨by unfold detached;rw [← last.symbol];exact a,b⟩⟩
  | assignment _ _ _ p sub rest =>
    simp only [Node.children,List.all_append,List.all_cons,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,goal p sub rfl,children rest ok.2.2⟩

private theorem marked (marks : List Bool) (ok : xs.all detached = true) :
    (LegacyAudit.restored marks xs).all detached = true := by
  induction xs generalizing marks with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [LegacyAudit.restored]
    exact Bool.and_eq_true_iff.mpr ⟨by cases x <;> exact a,ih _ b⟩

private theorem markedNode (mask : List Bool) (good : y.children.all detached = true) :
    (restoreSpans mask y).children.all detached = true := by
  cases y with
  | production => rw [LegacyAudit.production]; exact marked _ good
  | _ => exact good

theorem boundary (site : Site ctx x) (ok : detached x = true)
    (a : x.symbol ≠ some .FunctionBody) (b : x.symbol ≠ some .ClassStaticBlockBody) :
    x.children.all detached = true := by
  cases x with
  | terminal => rfl
  | token k t cs =>
    obtain ⟨_,_,_,_,doc,found,_,_⟩ := site
    obtain ⟨_,_,parsed⟩ := doc.syntaxTree
    obtain ⟨_,_,_,_,rfl⟩ := ModuleCoverage.Expressions.tokenContents parsed found
    exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩
  | production k ts ρ xs =>
    obtain ⟨c,p⟩ := generated site
    have h := isolated c k ok (fun e => a (congrArg some e)) (fun e => b (congrArg some e))
    generalize eq : Node.production k ts ρ xs = x at p
    cases p with
    | make lic step mask =>
      obtain ⟨_,m,_,_,d,rfl⟩ := lic
      have good := refined step (forest d (List.all_eq_true.mp h _ m))
      exact markedNode _ good

end Ecma262.Runtime.ExpressionCoverage.Total

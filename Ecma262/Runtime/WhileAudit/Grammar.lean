module

public import Ecma262.Runtime.WhileAudit.Execution
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WhileAudit
open Grammar ASI

def Phase.goal : Phase → NT
  | .test => .WhileStatement
  | .body => .DoWhileStatement

def Phase.testIndex : Phase → Nat
  | .test => 2
  | .body => 4

def Phase.bodyIndex : Phase → Nat
  | .test => 4
  | .body => 1

/-- Keep the actual expression and statement nodes. Both parse goals
pass Yield and Await to the test and enable In there. The statement
inherits Return too. Spans are independently restored after ASI. -/
inductive Layout : Phase → Node → Node → Node → Prop where
  | pre (kw : spelling w = [119,104,105,108,101]) (lp : spelling l = [40])
      (rp : spelling u = [41]) :
    Layout .test (.production .WhileStatement ts ρ [.terminal w,.terminal l,
      .production .Expression et eρ es,.terminal u,.production .Statement st sρ ss])
      (.production .Expression et eρ es) (.production .Statement st sρ ss)
  | post (start : spelling d = [100,111]) (kw : spelling w = [119,104,105,108,101])
      (lp : spelling l = [40]) (rp : spelling u = [41]) (semi : spelling z = [59]) :
    Layout .body (.production .DoWhileStatement ts ρ [.terminal d,.production .Statement st sρ ss,
      .terminal w,.terminal l,.production .Expression et eρ es,.terminal u,.terminal z])
      (.production .Expression et eρ es) (.production .Statement st sρ ss)

variable {p : Phase} {tree test stmt : Node}

theorem Layout.operands (layout : Layout p tree test stmt) :
    tree.children[p.testIndex]? = some test ∧ tree.children[p.bodyIndex]? = some stmt ∧
    test.symbol = some .Expression ∧ stmt.symbol = some .Statement := by
  cases layout <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem generated (p : Phase) (d : Parse cfg p.goal args ts) :
    ∃ test stmt, Layout p (root d) test stmt := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change ∃ e s, Layout p (.production p.goal _ _ sub.forest) e s
    generalize _ ++ [] = stream at sub
    cases p with
    | test =>
      change _ ∈ rulesWhileStatement at rule
      simp only [rulesWhileStatement,List.mem_singleton] at rule
      cases rule
      cases sub with
      | word kw next =>
        cases next with
        | word l next =>
          cases next with
          | call _ _ _ _ next =>
            cases next with
            | word u next =>
              cases next with
              | call _ _ _ _ done =>
                cases done
                exact ⟨_,_,.pre (by simp [spelling,kw]) (by simp [spelling,l]) (by simp [spelling,u])⟩
    | body =>
      change _ ∈ rulesDoWhileStatement at rule
      simp only [rulesDoWhileStatement,List.mem_singleton] at rule
      cases rule
      cases sub with
      | word start next =>
        cases next with
        | call _ _ _ _ next =>
          cases next with
          | word kw next =>
            cases next with
            | word l next =>
              cases next with
              | call _ _ _ _ next =>
                cases next with
                | word u next =>
                  cases next with
                  | word semi done =>
                    cases done
                    exact ⟨_,_,.post (by simp [spelling,start]) (by simp [spelling,kw])
                      (by simp [spelling,l]) (by simp [spelling,u]) (by simp [spelling,semi])⟩

private theorem children (proof : Refines c (.production nt ts ρ xs) y)
    (choice : nt = .WhileStatement ∨ nt = .DoWhileStatement) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  rcases choice with rfl|rfl
  all_goals
    cases proof with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

theorem Layout.refine (layout : Layout p tree test stmt) (step : Refines c tree y)
    (mask : List Bool) : ∃ e s, Layout p (restoreSpans mask y) e s := by
  cases layout with
  | pre kw lp rp =>
    obtain ⟨_,rfl,steps⟩ := children step (.inl rfl)
    cases steps with
    | cons a steps =>
      cases a
      cases steps with
      | cons b steps =>
        cases b
        cases steps with
        | cons expr steps =>
          obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv expr
          cases steps with
          | cons d steps =>
            cases d
            cases steps with
            | cons body done =>
              obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv body
              cases done
              exact ⟨_,_,.pre kw lp rp⟩
  | post start kw lp rp semi =>
    obtain ⟨_,rfl,steps⟩ := children step (.inr rfl)
    cases steps with
    | cons a steps =>
      cases a
      cases steps with
      | cons body steps =>
        obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv body
        cases steps with
        | cons b steps =>
          cases b
          cases steps with
          | cons d steps =>
            cases d
            cases steps with
            | cons expr steps =>
              obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv expr
              cases steps with
              | cons f steps =>
                cases f
                cases steps with
                | cons g done =>
                  cases g
                  cases done
                  exact ⟨_,_,.post start kw lp rp semi⟩

theorem fromText (p : Phase) (parsed : RefinedText cfg p.goal args text tree) :
    ∃ test stmt, Layout p tree test stmt := by
  cases parsed with
  | parsed _ parse _ ref =>
    obtain ⟨_,_,layout⟩ := generated p parse
    exact layout.refine ref.refines _

end Ecma262.Runtime.WhileAudit

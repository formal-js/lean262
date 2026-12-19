module

public import Ecma262.Runtime.SourceAgreement.Internal.Unique
public import Ecma262.Runtime.SourceDecision

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Internal
open Grammar ASI Chart Chart.Total Localization

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

theorem answers {P : α → Prop} (same : ∀ x y, P x → P y → x = y) (a b : Answer P) : a = b := by
  cases a with
  | no missing =>
    cases b with
    | no => rfl
    | yes _ good => exact (missing _ good).elim
  | yes _ good =>
    cases b with
    | no missing => exact (missing _ good).elim
    | yes _ other => cases same _ _ good other;rfl

theorem answer (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false)
    (a b : Answer (RefinedText c goal args src)) : a = b :=
  answers (fun _ _ p q => unique h syn internal p q) a b

/-- The budget of the fast chart, insertion and rejection checks
cannot change the tree, even if only one run reaches the fallback. -/
theorem fuel (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (a b : Nat) :
    totalReadSource c goal args syn src a = totalReadSource c goal args syn src b :=
  answer h syn internal _ _

theorem fast (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (budget fastBudget : Nat)
    (strategy : InsertionStrategy) :
    match readSource c goal args syn src fastBudget strategy with
    | .ok (some t) => totalReadSource c goal args syn src budget = .yes t.val t.property
    | _ => True := by
  split
  · exact answer h syn internal _ _
  · trivial

theorem rejection (syn : LexicalAudit.syntactic goal) (budget fastBudget : Nat) :
    match rejectSource c goal args syn src fastBudget with
    | .ok (some bad) => totalReadSource c goal args syn src budget =
        .no (fun _ ok => ok.derivation.excludes_failure bad.down)
    | _ => True := by
  split
  · rename_i bad _
    cases totalReadSource c goal args syn src budget with
    | yes _ p => exact (p.derivation.excludes_failure bad.down).elim
    | no => rfl
  · trivial

theorem resolver (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false)
    (a b : Resolver c goal args src) : a = b :=
  funext fun _ => answers (fun _ _ p q => unique h syn internal p.1 q.1) _ _

/-- A single total read can answer even a test that fails on the first
tree. In that case the proof rules out any other satisfying tree. -/
def single (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false)
    (result : Answer (RefinedText c goal args src)) : Resolver c goal args src :=
  fun test => match result with
  | .no missing => .no (fun _ ok => missing _ ok.1)
  | .yes tree parsed =>
    if ok : test tree then .yes tree ⟨parsed,ok⟩
    else .no fun _ good => ok ((unique h syn internal good.1 parsed) ▸ good.2)

theorem single_eq (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (budget fuel : Nat) :
    single h syn internal (totalReadSource c goal args syn src budget) =
      resolveSource c goal args syn src fuel :=
  resolver h syn internal _ _

theorem prepared_eq (h : Fixed) (entry : SourceCode.Entry) (f : SourceCode.Features)
    (src : Source) (budget fuel : Nat) :
    SourceDecision.prepared entry f src budget =
      single h (by cases entry <;> rfl) (by cases entry <;> rfl)
        (totalReadSource (entry.config f) entry.goal [] (by cases entry <;> rfl) src fuel) :=
  resolver h (by cases entry <;> rfl) (by cases entry <;> rfl) _ _

theorem acceptance (h : Fixed) (entry : SourceCode.Entry) (f : SourceCode.Features)
    (src : Source) (budget fuel : Nat) :
    SourceDecision.totalAccepted entry f src budget =
      SourceDecision.totalAccepted entry f src fuel :=
  answers (fun _ _ p q => tree h p.parsed q.parsed) _ _

end Ecma262.Runtime.SourceAgreement.Internal

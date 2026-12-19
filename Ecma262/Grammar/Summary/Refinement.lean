module

public import Ecma262.Grammar.Summary.Transport
public import Ecma262.Grammar.Refinement

@[expose] public section

namespace Ecma262.Grammar.Summary.Reminder

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The full selected alternatives. These include the invisible
no-LineTerminator assertions and the Await parameter restriction. -/
def rule (r : Reminder) : Rule :=
  match r with
  | .PrimaryExpression | .CallExpression | .ArrowParameters =>
      ⟨[],[.call r.cover [.pass .Yield,.pass .Await]],.always⟩
  | .UnaryExpression => ⟨[(.Await,true)],[.call r.cover [.pass .Yield]],.always⟩
  | .AssignmentExpression =>
      ⟨[],[.call r.cover [.pass .Yield,.pass .Await],.word [61],
        .call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]],.always⟩
  | .AwaitUsingDeclaration =>
      ⟨[],[.call r.cover [.pass .Yield],.noLT,
        .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern],.word [59]],.always⟩
  | .AsyncArrowFunction =>
      ⟨[],[.call r.cover [.pass .Yield,.pass .Await],.noLT,.word [61,62],
        .call .AsyncConciseBody [.pass .In]],.always⟩

theorem indexed (c : Config) (r : Reminder) :
    (rows r.target.1)[r.target.2]? = some r.rule ∧
    (productions c r.target.1)[r.target.2]? = some r.rule ∧
    listed r.cover = true ∧ listed r.goal = true := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

def arguments (ρ : Env) : Reminder → List Argument
  | .AwaitUsingDeclaration | .AsyncArrowFunction => []
  | .UnaryExpression => [if ρ .Yield then .on .Yield else .off .Yield]
  | _ => arrowArgs ρ

def applies (x : Node) : Reminder → Bool
  | .AssignmentExpression => isDestructuring x
  | _ => true

/-- The parser's obligation at the matched occurrence uses precisely
the first child's span. Ordinary assignments to a reference do not
require a reparse as a pattern. -/
theorem request {c : Config} {ρ : Env} {ts rest : Stream}
    (r : Reminder) (span : Stream)
    (d : Derivation c (productions c) ρ r.rule.rhs ts rest) :
    ∃ x xs, d.forest = x :: xs ∧ x.symbol = some r.cover ∧
      Supplemental.request (.production r.target.1 span ρ d.forest) =
      if r.applies x then some ⟨0,x,r.goal,r.arguments ρ⟩ else none := by
  cases r <;> simp only [rule,cover] at d <;> cases d
  case AssignmentExpression.call word =>
    cases word with
    | word spelling last =>
      cases last with
      | call _ _ _ _ done =>
        cases done
        refine ⟨_,_,rfl,rfl,?_⟩
        simp only [target,Derivation.forest,Supplemental.request,Supplemental.assignmentRequest,
          Supplemental.assignmentContext,Supplemental.terminal,Node.symbol,Node.text,Node.span,
          Grammar.spelling,List.flatMap_cons,List.flatMap_nil,List.append_nil,spelling,applies,
          goal,arguments,Option.isNone_none,beq_self_eq_true,Bool.true_and,Bool.and_true,
          List.length_nil]
        rfl
  case AwaitUsingDeclaration.call no =>
    cases no with
    | noLT _ bindings =>
      cases bindings with
      | call _ _ _ _ semi =>
        cases semi with
        | word _ done =>
          cases done
          exact ⟨_,_,rfl,rfl,rfl⟩
  case AsyncArrowFunction.call no =>
    cases no with
    | noLT _ arrow =>
      cases arrow with
      | word _ body =>
        cases body with
        | call _ _ _ _ done =>
          cases done
          exact ⟨_,_,rfl,rfl,rfl⟩
  all_goals
    rename_i done
    cases done
    exact ⟨_,_,rfl,rfl,rfl⟩

/-- Any actual reparse requested above can be run against just the
referenced rules. The forest, hence the tree used for refinements
inside that replacement, is preserved. -/
theorem replacement {c : Config} (r : Reminder) (x : Node) (ρ : Env)
    (off : c.annexB = false) (xs : List Node) :
    (∃ d : Parse c r.goal (r.arguments ρ) x.span, d.forest = xs) ↔
    (∃ d : Goal c r.goal (r.arguments ρ) x.span, d.forest = xs) := by
  obtain ⟨_,member⟩ := listed_iff.mp (indexed c r).2.2.2
  exact goal_forests member off xs

/-- Two additional contexts in the main-body early errors reuse the
assignment refinement. They introduce no extra supplemental goal. -/
def Site (x : Node) (q : Supplemental.Request) (r : Reminder) : Prop :=
  q.cover.symbol = some r.cover ∧ q.goal = r.goal ∧
  ((x.symbol = some r.target.1 ∧ q.index = 0) ∨
   (r = .AssignmentExpression ∧ isDestructuring q.cover = true ∧
    ((x.symbol = some .DestructuringAssignmentTarget ∧ q.index = 0) ∨
     (x.symbol = some .ForInOfStatement ∧ (q.index = 2 ∨ q.index = 3)))))

theorem all_requests {x : Node} {q : Supplemental.Request}
    (found : Supplemental.request x = some q) : ∃ r, Site x q r := by
  unfold Supplemental.request at found
  split at found
  all_goals try contradiction
  all_goals try unfold Supplemental.assignmentRequest at found
  all_goals
    split at found <;> try contradiction
    rename_i matched
    cases found
  · exact ⟨.PrimaryExpression,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.ArrowParameters,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.CallExpression,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.AsyncArrowFunction,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.UnaryExpression,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.AwaitUsingDeclaration,eq_of_beq matched,rfl,.inl ⟨rfl,rfl⟩⟩
  all_goals
    have ok := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp matched).1
    refine ⟨.AssignmentExpression,eq_of_beq ok.1,rfl,?_⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,ok.2,.inl ⟨rfl,rfl⟩⟩
  · exact .inr ⟨rfl,ok.2,.inr ⟨rfl,.inl rfl⟩⟩
  · exact .inr ⟨rfl,ok.2,.inr ⟨rfl,.inr rfl⟩⟩

theorem requested_forests {c : Config} {x : Node} {q : Supplemental.Request}
    (found : Supplemental.request x = some q) (off : c.annexB = false) (xs : List Node) :
    (∃ d : q.Parse c, d.forest = xs) ↔ (∃ d : Goal c q.goal q.args q.cover.span, d.forest = xs) := by
  obtain ⟨r,_,eq,_⟩ := all_requests found
  have listedGoal : listed q.goal = true := by rw [eq]; exact (indexed c r).2.2.2
  obtain ⟨_,slot⟩ := listed_iff.mp listedGoal
  exact goal_forests slot off xs

end Ecma262.Grammar.Summary.Reminder

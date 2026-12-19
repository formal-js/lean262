module

public import Ecma262.Runtime.OperatorsAudit
public import Ecma262.Runtime.LogicalAudit
public import Ecma262.Runtime.DestructuringAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar ScriptSyntax
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

inductive Op where
  | plain
  | compound (b : BinaryOp)
  | logical (l : Logical)

def Op.word : Op → List Nat
  | .plain => [61]
  | .compound b => OperatorsAudit.symbol b ++ [61]
  | .logical l => (LogicalAudit.Binary.store l).text

def row (atom : Atom) : Rule :=
  ⟨[],[.call .LeftHandSideExpression [.pass .Yield,.pass .Await],atom,
    .call .AssignmentExpression LogicalAudit.params],.always⟩

def stores : List Rule :=
  [row (.word [61]),row (.call .AssignmentOperator [])] ++
    [Logical.and,.or,.coalesce].map (fun l => row (.word (Op.logical l).word))

def other : List Rule :=
  [LogicalAudit.pass .ConditionalExpression,
   ⟨[(.Yield,true)],[.call .YieldExpression [.pass .In,.pass .Await]],.always⟩,
   LogicalAudit.pass .ArrowFunction,LogicalAudit.pass .AsyncArrowFunction]

theorem grammar (c : Config) : productions c .AssignmentExpression = other ++ stores := rfl

/-- A compound operator has its own nonterminal. The plain and logical
operators are terminals at the AssignmentExpression production itself. -/
inductive Operator : Op → Node → Prop
  | plain (word : spelling op = [61]) : Operator .plain (.terminal op)
  | logical (l : Logical) (word : spelling op = (Op.logical l).word) :
      Operator (.logical l) (.terminal op)
  | compound (b : BinaryOp) (word : spelling op = (Op.compound b).word) :
      Operator (.compound b) (.production .AssignmentOperator ts ρ [.terminal op])

def tree (span : Stream) (ρ : Env) (lhs op rhs : Node) :=
  Node.production .AssignmentExpression span ρ [lhs,op,rhs]

structure Form (lhs op rhs : Node) (kind : Op) : Prop where
  left : lhs.symbol = some .LeftHandSideExpression
  middle : Operator kind op
  right : rhs.symbol = some .AssignmentExpression

private theorem compound (m : rule ∈ productions c .AssignmentOperator)
    (d : Derivation c (productions c) ρ rule.rhs src rest) (ts : Stream) :
    ∃ b, Operator (.compound b) (.production .AssignmentOperator ts ρ d.forest) := by
  rw [(OperatorsAudit.compound_rules c).1] at m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  cases d with
  | word e next =>
    cases next
    exact ⟨b,.compound b (by simpa [Op.word,spelling] using e)⟩

theorem extract (member : rule ∈ stores)
    (d : Derivation c (productions c) ρ rule.rhs src rest) :
    ∃ lhs op rhs kind, d.forest = [lhs,op,rhs] ∧ Form lhs op rhs kind := by
  rw [stores,List.mem_append] at member
  rcases member with a|b
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl
    · unfold row at d
      cases d with
      | call _ _ _ _ more =>
        cases more with
        | word e last =>
          cases last with
          | call _ _ _ _ done =>
            cases done
            exact ⟨_,_,_,.plain,rfl,rfl,.plain (by simpa [spelling] using e),rfl⟩
    · unfold row at d
      cases d with
      | call _ _ _ _ more =>
        cases more with
        | call rule _ sub _ last =>
          cases last with
          | call _ _ _ _ done =>
            cases done
            obtain ⟨_,op⟩ := compound rule sub _
            exact ⟨_,_,_,_,rfl,rfl,op,rfl⟩
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
    obtain ⟨_,_,_,eq,w,left,right⟩ := LogicalAudit.Binary.forest (b := .store l) d
    exact ⟨_,_,_,_,eq,left,.logical l w,right⟩

private theorem inheritOne (m : rule ∈ other)
    (d : Derivation c (productions c) ρ rule.rhs src rest) :
    ∃ k ∈ [NT.ConditionalExpression,.YieldExpression,.ArrowFunction,.AsyncArrowFunction],
      ∃ x, d.forest = [x] ∧ x.symbol = some k := by
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases d with
    | call _ _ _ _ done =>
      cases done
      refine ⟨_,?_,_,rfl,rfl⟩
      decide

/-- The remaining alternatives are inherited single-child evaluations.
All nontrivial assignment rows have a single distinguished operator. -/
theorem generated (d : Parse c .AssignmentExpression args ts) :
    (∃ k ∈ [NT.ConditionalExpression,.YieldExpression,.ArrowFunction,.AsyncArrowFunction],
      ∃ x, (root d).children = [x] ∧ x.symbol = some k) ∨
    (∃ lhs op rhs kind ρ, root d = tree ts ρ lhs op rhs ∧ Form lhs op rhs kind) := by
  cases d with
  | call m _ sub _ next =>
    cases next
    rw [grammar,List.mem_append] at m
    rcases m with here|store
    · exact .inl (inheritOne here sub)
    · obtain ⟨_,_,_,_,eq,form⟩ := extract store sub
      refine .inr ⟨_,_,_,_,bindArgs c (fun _ => false) args,?_,form⟩
      exact congrArg (Node.production .AssignmentExpression _ _) eq

end Ecma262.Runtime.AssignmentAudit

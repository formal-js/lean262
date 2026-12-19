module

public import Ecma262.Runtime.StatementAudit.Simple

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path : List Nat}
  {tail : Bool} {x : Node}

def immediate : List NT :=
  simpleKinds ++ [.BreakStatement,.ContinueStatement,.ReturnStatement,.BlockStatement,
    .VariableStatement,.IfStatement,.WithStatement,.LabelledStatement,.TryStatement]

private def validParent (nt : NT) (row : Rule) : Bool :=
  match row.rhs with
  | [.call k _] =>
    (!immediate.contains k || nt == .Statement) &&
    (k != .Statement || nt == .StatementListItem) && k != .StatementListItem
  | _ => false

theorem Edge.parents (w : nt ∈ wrappers) (edge : Edge c nt ρ k σ) :
    (k ∈ immediate → nt = .Statement) ∧
    (k = .Statement → nt = .StatementListItem) ∧ k ≠ .StatementListItem := by
  have table : (productions c nt).all (validParent nt) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,m,args,eq,_⟩ := edge
  have good := List.all_eq_true.mp table row m
  simp [validParent,eq] at good
  exact ⟨fun h => good.1.1.resolve_left (by simp [h]),fun h =>
    good.1.2.resolve_left (by simp [h]),good.2⟩

inductive ImmediatePath (k : NT) (ts : Grammar.Stream) (ρ : Env) (xs : List Node) :
    NT → Node → Prop where
  | base : ImmediatePath k ts ρ xs k (.production k ts ρ xs)
  | stmt : ImmediatePath k ts ρ xs .Statement
      (.production .Statement stmtTokens stmtEnv [.production k ts ρ xs])
  | item : ImmediatePath k ts ρ xs .StatementListItem
      (.production .StatementListItem vs τ [.production .Statement stmtTokens stmtEnv [.production k ts ρ xs]])

theorem Focus.immediatePath (p : Focus c nt x path tail s) (kind : k ∈ immediate)
    (leaf : s.tree = .production k ts ρ xs) : ImmediatePath k ts ρ xs nt x := by
  induction p with
  | leaf =>
    cases leaf
    exact .base
  | next w edge _ ih =>
    have parents := edge.parents w
    cases ih leaf with
    | base => cases parents.1 kind; exact .stmt
    | stmt => cases parents.2.1 rfl; exact .item
    | item => exact False.elim (parents.2.2 rfl)

theorem Focus.not_tail (p : Focus c nt x path tail s) (no : tail = false) : s.tail = false := by
  induction p with
  | leaf => exact no
  | next w _ _ ih =>
    apply ih
    cases no
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Ecma262.Runtime.StatementAudit

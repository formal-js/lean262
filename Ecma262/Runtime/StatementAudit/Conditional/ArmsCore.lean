module

public import Ecma262.Runtime.StatementAudit.Conditional.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage.Script (Supply)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {opts : Options} {c : Config} {n x y : Node} {s t root : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat} {k : NT} {i : Nat}

/-- Recurse through conditional arms and their wrappers. An expression
can contain many statements in nested function code, but these are
not arms of this conditional. -/
def arms : Node → Bool := Node.fold fun node below =>
  match node.symbol with
  | some nt =>
    if nt == .IfStatement || wrappers.contains nt then below.all id
    else if nt == .BlockStatement then Blocks.simpleTree node
    else if nt == .FunctionDeclaration then Hoistable.simpleTree node
    else !leaves.contains nt || simpleKinds.contains nt
  | none => true

private theorem down (test : arms (.production k ts ρ xs) = true)
    (kind : k = .IfStatement ∨ k ∈ wrappers) (m : x ∈ xs) : arms x = true := by
  have yes : (k == .IfStatement || wrappers.contains k) = true := by simpa using kind
  unfold arms at test
  rw [Node.fold,Supplemental.fold_children] at test
  simp only [show (Node.production k ts ρ xs).symbol = some k from rfl,yes,ite_true] at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem m)

private theorem focused (p : Focus c k x path tail s) (test : arms x = true) :
    arms s.tree = true := by
  induction p with
  | leaf => exact test
  | next m _ _ ih => exact ih (down test (.inr m) (.head _))

theorem Visit.arm (p : Visit r n s i x) (site : Target r n s)
    (h : arms s.tree = true) : arms x = true := by
  obtain ⟨_,_,_,leaf⟩ := site.production
  have mem := List.mem_of_getElem? p.child
  rw [leaf] at mem h
  exact down h (.inl rfl) mem

theorem Below.arms (p : Below r n root s) (start : Target r n root)
    (test : Conditional.arms root.tree = true) : Conditional.arms s.tree = true := by
  induction p with
  | top => exact test
  | more prev step _ ih => exact focused step.focus (step.visit.arm (prev.target start) ih)

private theorem other_arm (test : arms (.production k ts ρ xs) = true)
    (m : k ∈ pending) (other : k ≠ .IfStatement) (complex : k ∉ simpleKinds)
    (fn : k ≠ .FunctionDeclaration) :
    k = .BlockStatement ∧ Blocks.simpleTree (.production k ts ρ xs) = true := by
  have leaf := (List.mem_filter.mp m).1
  have disjoint : ∀ nt ∈ wrappers, nt ∉ leaves := by decide
  have no : k ∉ wrappers := fun mem => disjoint k mem leaf
  unfold arms at test
  rw [Node.fold] at test
  simpa [Node.symbol,other,no,fn,leaf,complex] using test

theorem with_blocks (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (start : Target r n root)
    (h : arms root.tree = true) : TypedReady r opts n y root k := by
  constructor
  · intro t site
    apply expressions_with clean
    cases site with
    | condition _ target => exact ⟨_,target.occurrence⟩
    | statement _ p _ => exact ⟨_,p.here.1⟩
  · intro s below site i pos ts ρ xs visit _ _ _ _ excluded d eq good
    have test := visit.arm site (below.arms start h)
    exact (excluded (Hoistable.plain_of_shape ⟨d,eq,good⟩ test)).elim
  · intro s below i x t step k m sym other complex
    have test := focused step.focus (step.visit.arm (below.target start) (below.arms start h))
    obtain ⟨_,_,_,leaf⟩ := step.focus.actual sym
    have no : k ≠ .FunctionDeclaration := by
      intro eq
      subst k
      exact Hoistable.not_statement step.focus (by decide) leaf
    rw [leaf] at test
    obtain ⟨rfl,block⟩ := other_arm test m other complex no
    rw [←leaf] at block
    exact step.block sym (block_result ok clean step.origin sym step.here.1 step.here.2 block)

end Ecma262.Runtime.StatementAudit.Conditional

module

public import Ecma262.Runtime.PatternAudit.Matcher

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp RegExp.Compilation Grammar
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
variable {m : Mode} {d : Direction}

private def Good (out : Option (Matcher m d)) : Prop := ∀ f, out = some f → Safe f
private theorem Good.none : Good (m := m) (d := d) .none := by intro _ h; cases h
private theorem Good.pure {f : Matcher m d} (ok : Safe f) : Good (some f) := by
  rintro _ h; cases h; exact ok
private theorem Good.bind {u : Option α} {k : α → Option (Matcher m d)}
    (step : ∀ x, Good (k x)) : Good (u >>= k) := by
  cases u
  · exact Good.none
  · exact step _
private theorem Good.more {dir : Direction} {u : Option (Matcher m dir)}
    {k : Matcher m dir → Option (Matcher m d)} (ok : Good u)
    (step : ∀ x, Safe x → Good (k x)) : Good (u >>= k) := by
  cases u
  · exact Good.none
  · exact step _ (ok _ rfl)

private def Compiles (c : Compiler m) := ∀ path record dir, Good (c path record dir)
private def Children (cs : List (Compiler m)) := ∀ c ∈ cs, Compiles c

private theorem literal (r : Record m) (n : Nat) : Good (d := d) (characterMatcher r n) := by
  unfold characterMatcher
  split <;> split <;> first | exact Good.none | exact Good.pure (consuming _ _)

private theorem resolve' (annexB : Bool) (q : Request) (r : Record m) :
    Good (d := d) (Compilation.resolve annexB q r d) := by
  cases q <;> rw [Compilation.resolve]
  · exact Good.none
  · exact Good.bind fun _ => Good.pure (charClass _ _ _)
  · exact Good.bind fun _ => Good.pure (charClass _ _ _)

private theorem escape (code : ClassCode m) (pattern node : Node) (r : Record m)
    (ok : ∀ dir, Good (code r dir)) : Good (d := d) (escapeWith code pattern r node) := by
  unfold escapeWith
  split
  · exact Good.bind fun _ => Good.pure (reference _ _)
  · exact Good.bind fun _ => literal _ _
  · exact ok _
  · exact Good.bind fun _ => Good.bind fun _ => Good.pure (reference _ _)
  · exact Good.none

private theorem assertion' (path : List Nat) (r : Record m) (node : Node)
    (children : List (Compiler m)) (ok : Children children) :
    Good (compileAssertion path r d node children) := by
  unfold compileAssertion
  split
  · exact ok _ (by simp) _ _ _
  · split
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.none
  · apply Good.more
    · exact ok _ (by simp) _ _ _
    · exact fun _ h => Good.pure (look h _)
  · exact Good.none

private theorem atom (code : ClassCode m) (pattern : Node) (path : List Nat) (r : Record m)
    (node : Node) (children : List (Compiler m)) (ok : Children children)
    (known : ∀ dir, Good (code r dir)) : Good (atomWith code pattern path r d node children) := by
  unfold atomWith
  split
  · exact known _
  · split
    · exact Good.pure (consuming _ _)
    · exact literal _ _
    · exact Good.none
  · split
    · exact literal _ _
    · exact Good.none
  · exact escape _ _ _ _ known
  · apply Good.bind; intro i
    apply Good.more
    · exact ok _ (by simp) _ _ _
    · exact fun _ h => Good.pure (capturing _ h)
  · apply Good.bind; intro i
    apply Good.more
    · exact ok _ (by simp) _ _ _
    · exact fun _ h => Good.pure (capturing _ h)
  · exact ok _ (by simp) _ _ _
  · exact ok _ (by simp) _ _ _
  · exact Good.none

private theorem emit' (pattern : Node) (annexB : Bool) (node : Node) (children : List (Compiler m))
    (ok : Children children) : Compiles (emit pattern annexB node children) := by
  intro path r dir
  unfold emit step
  split
  · exact ok _ (by simp) _ _ _
  · exact ok _ (by simp) _ _ _
  · exact ok _ (by simp) _ _ _
  · apply Good.more
    · exact ok _ (by simp) _ _ _
    intro left l
    apply Good.more
    · exact ok _ (by simp) _ _ _
    exact fun _ h => Good.pure (alternatives l h)
  · exact Good.pure empty
  · apply Good.more
    · exact ok _ (by simp) _ _ _
    intro first a
    apply Good.more
    · exact ok _ (by simp) _ _ _
    exact fun _ h => Good.pure (sequence a h)
  · split
    · apply Good.bind; intro base
      apply Good.more
      · exact ok _ (by simp) _ _ _
      exact fun _ h => Good.bind fun _ => Good.pure (quant h _ _ _)
    · exact Good.none
  · exact assertion' _ _ _ _ ok
  · exact assertion' _ _ _ _ ok
  · exact atom _ _ _ _ _ _ ok fun _ => resolve' _ _ _
  · exact atom _ _ _ _ _ _ ok fun _ => resolve' _ _ _
  · exact Good.none

mutual
private theorem folded (pattern : Node) (annexB : Bool) (node : Node) :
    Compiles (m := m) (node.fold (emit pattern annexB)) := by
  cases node with
  | terminal =>
    rw [Node.fold]; exact emit' _ _ _ _ (by simp [Children])
  | token _ _ xs | production _ _ _ xs =>
    rw [Node.fold]; exact emit' _ _ _ _ (foldedChildren pattern annexB xs)
termination_by structural node

private theorem foldedChildren (pattern : Node) (annexB : Bool) (nodes : List Node) :
    Children (m := m) (Node.foldChildren (emit pattern annexB) nodes) := by
  cases nodes with
  | nil => simp [Children, Node.foldChildren]
  | cons x xs =>
    intro c mem
    rw [Node.foldChildren,List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact folded pattern annexB x
    · exact foldedChildren pattern annexB xs _ mem
termination_by structural nodes
end

/-- No assumption on the pattern tree. Every successful compilation of any
subpattern preserves the continuation invariant, including lookbehind. -/
theorem compiler {pattern : Node} {annexB : Bool} {path : List Nat} {r : Record m}
    {f : Matcher m d} (eq : compileSubpattern pattern annexB path r d = some f) : Safe f :=
  folded pattern annexB pattern path r d f eq

theorem compiled {pattern : Node} {annexB : Bool} {r : Record m}
    {f : PatternMatcher m} (ok : RegExp.compile pattern annexB r = some f)
    {input : List m.Character} {i : Nat} {hi : i ≤ input.length} {out : MatchState input.length}
    (hit : f input i hi = some (.ok out)) :
    i ≤ out.index ∧ out.captures.length = r.capturingGroupsCount := by
  unfold RegExp.compile at ok
  cases e : compileSubpattern pattern annexB [] r .forward with
  | none => rw [e] at ok; cases ok
  | some compiled =>
    rw [e] at ok
    cases ok
    unfold compilePattern at hit
    have h := (compiler e).run hit
    simpa only [Direction.advances,List.length_replicate] using h
end Ecma262.Runtime.PatternAudit

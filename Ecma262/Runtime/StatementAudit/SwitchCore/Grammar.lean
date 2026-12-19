module

public import Ecma262.Runtime.StatementAudit.Switch
public import Ecma262.Runtime.StatementAudit.BlocksCore
public import Ecma262.Runtime.StatementAudit.BindingPatterns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar SourceCode ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {c : Config} {n x y : Node} {s root : Site}
    {path pos : List Nat} {k nt : NT} {ts us : Stream} {ρ σ : Env} {xs ys : List Node}

def simpleItemTest : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _ [x@(.production j ..)]] =>
    simpleKinds.contains j || j == .BreakStatement ||
      j == .VariableStatement ||
      (j == .BlockStatement && Blocks.simpleTree x)
  | .production .StatementListItem _ _ [.production .Declaration _ _ [(.production .LexicalDeclaration ..)]] =>
    true
  | _ => false

/-- Only the direct clause items are inspected. There are no bounds on
case clauses, default position, empty clauses, or fall-through chains. -/
def simpleTree : Node → Bool := Node.fold fun node below =>
  if node.symbol == some .StatementListItem then simpleItemTest node
  else if node.symbol == some .Expression then true else below.all id

private theorem descend (test : simpleTree (.production nt ts ρ xs) = true)
    (other : nt ≠ .StatementListItem ∧ nt ≠ .Expression) (mem : x ∈ xs) : simpleTree x = true := by
  unfold simpleTree at test
  rw [Node.fold,Supplemental.fold_children] at test
  have diff : (nt == NT.StatementListItem) = false := by simp [other.1]
  have skipExpr : (nt == NT.Expression) = false := by simp [other.2]
  change (if (nt == .StatementListItem) then _ else if nt == .Expression then true else (xs.map simpleTree).all id) = true at test
  rw [diff,skipExpr] at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem mem)

theorem Trace.simple (trace : Trace root path x) (test : simpleTree root.tree = true) :
    simpleTree x = true := by
  induction trace with
  | root => exact test
  | child _ level index ih =>
    have diff : ∀ k ∈ NT.SwitchStatement :: levels, k ≠ .StatementListItem ∧ k ≠ .Expression := by decide
    exact descend ih (diff _ level) (List.mem_of_getElem? index)

theorem clause_item (trace : Trace root path x) (d : Direct x path y pos)
    (focus : Focus c .StatementListItem y pos false s) (test : simpleTree root.tree = true) :
    simpleItemTest y = true := by
  have each : simpleTree y = true := by
    have ready := trace.simple test
    clear trace focus
    induction d with
    | first => exact descend ready (by decide) (.head _)
    | prior _ ih => exact ih (descend ready (by decide) (.head _))
    | last => exact descend ready (by decide) (.tail _ (.head _))
  obtain ⟨_,_,_,rfl⟩ := focus.production
  exact each

inductive Chosen (k : NT) (y : Node) (s : Site) : Prop where
  | simple (kind : k ∈ simpleKinds) : Chosen k y s
  | jump (kind : k = .BreakStatement) : Chosen k y s
  | variableItem (kind : k = .VariableStatement) : Chosen k y s
  | lexicalItem (kind : k = .LexicalDeclaration)
      (item : ∃ ts ρ us σ, y = .production .StatementListItem ts ρ [.production .Declaration us σ [s.tree]]) : Chosen k y s
  | blockItem (kind : k = .BlockStatement) (test : Blocks.simpleTree s.tree = true) : Chosen k y s

private theorem focus_leaf (p : Focus c .StatementListItem
    (.production .StatementListItem ts ρ [.production nt us σ [.production j t v ns]]) pos false s)
    (wrapper : nt ∈ wrappers) (stop : j ∈ leaves) : s.tree = .production j t v ns := by
  have no : ∀ i ∈ leaves, i ∉ wrappers := by decide
  cases p with
  | leaf m => exact False.elim (no _ m (by decide))
  | next _ _ p =>
    cases p with
    | leaf m => exact False.elim (no nt m wrapper)
    | next _ _ p =>
      cases p with
      | leaf => rfl
      | next wrapper => exact False.elim (no j stop wrapper)

theorem chosen (focus : Focus c .StatementListItem y pos false s)
    (test : simpleItemTest y = true) (tag : s.tree.symbol = some k) : Chosen k y s := by
  unfold simpleItemTest at test
  split at test
  · have all : ∀ j ∈ simpleKinds, j ∈ leaves := by decide
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with ((known|rfl)|rfl)|⟨rfl,clean⟩
    · have leaf := focus_leaf focus (by decide) (all _ known)
      rw [leaf] at tag
      cases tag
      exact .simple known
    · have leaf := focus_leaf focus (by decide) (by decide)
      rw [leaf] at tag
      cases tag
      exact .jump rfl
    · have leaf := focus_leaf focus (by decide) (by decide)
      rw [leaf] at tag
      cases tag
      exact .variableItem rfl
    · have leaf := focus_leaf focus (by decide) (by decide)
      rw [leaf] at tag
      cases tag
      exact .blockItem rfl (leaf.symm ▸ clean)
  · have leaf := focus_leaf focus (by decide) (by decide)
    rw [leaf] at tag
    cases tag
    apply Chosen.lexicalItem rfl
    rw [leaf]; exact ⟨_,_,_,_,rfl⟩
  · contradiction

end Ecma262.Runtime.StatementAudit.Switch

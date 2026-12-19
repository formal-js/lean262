module

public import Ecma262.Runtime.ExpressionCoverage.Script
public import Ecma262.Runtime.StatementAudit.BlocksNested
public import Ecma262.Runtime.StatementAudit.BlocksDeclarations
public import Ecma262.Runtime.StatementAudit.BodiesCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage (core)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {c : Config} {n x y : Node} {s root : Site}
    {path pos : List Nat} {k nt : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

private def stops := NT.VariableStatement :: NT.LexicalDeclaration :: simpleKinds

/-- Descend through braces and statement lists. The expression and
binding proofs cover simple statements and all lexical and variable declarations,
including arbitrary binding patterns and their initializers. -/
def simpleTree : Node → Bool := Node.fold fun node below =>
  match node.symbol with
  | some k =>
    if stops.contains k then true
    else (!leaves.contains k || k == .BlockStatement) && below.all id
  | none => true

private theorem child (test : simpleTree (.production nt ts ρ xs) = true)
    (descend : nt ∉ stops) (m : x ∈ xs) : simpleTree x = true := by
  unfold simpleTree at test
  rw [Node.fold,Supplemental.fold_children] at test
  change (if stops.contains nt then true else
    (!leaves.contains nt || nt == .BlockStatement) && (xs.map simpleTree).all id) = true at test
  rw [ite_eq_right (fun yes => descend (List.contains_iff_mem.mp yes))] at test
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 _ (List.mem_map_of_mem m)

private theorem direct (d : Direct x path y pos) (test : simpleTree x = true) :
    simpleTree y = true := by
  induction d with
  | first => exact child test (by decide) (.head _)
  | prior _ ih => exact ih (child test (by decide) (.head _))
  | last => exact child test (by decide) (.tail _ (.head _))

private theorem focused (p : Focus c nt y path tail s) (test : simpleTree y = true) :
    simpleTree s.tree = true := by
  induction p with
  | leaf => exact test
  | next m _ _ ih =>
    have disjoint : ∀ k ∈ wrappers, k ∉ stops := by decide
    exact ih (child test (disjoint _ m) (.head _))

private theorem inner (test : simpleTree (nested ts ρ us σ a b x) = true) :
    simpleTree x = true :=
  child (child test (by decide) (.head _)) (by decide) (.tail _ (.head _))

theorem Below.checked (p : Below c root y pos s) (test : simpleTree root.tree = true) :
    simpleTree s.tree = true := by
  induction p with
  | first eq d f =>
    rw [eq] at test
    exact focused f (direct d (inner test))
  | more _ eq d f ih =>
    rw [eq] at ih
    exact focused f (direct d (inner ih))

/-- A block reached directly (as in a try statement) need not be
wrapped in a BlockStatement. -/
theorem checkedItem (test : simpleTree (.production .Block ts ρ [.terminal a,x,.terminal b]) = true)
    (d : Direct x path y pos) (p : Focus c .StatementListItem y pos false s) :
    simpleTree s.tree = true :=
  focused p (direct d (child test (by decide) (.tail _ (.head _))))

def Ordinary (k : NT) (_x : Node) :=
  k ∈ simpleKinds ∨ k = .VariableStatement ∨
    k = .LexicalDeclaration

theorem simple_kind (test : simpleTree x = true) (sym : x.symbol = some k) (m : k ∈ leaves) :
    k = .BlockStatement ∨ Ordinary k x := by
  by_cases known : stops.contains k = true
  · right
    simpa [stops,Ordinary,or_assoc,or_comm,or_left_comm] using known
  left
  unfold simpleTree at test
  cases x with
  | terminal => contradiction
  | token | production =>
    rw [Node.fold] at test
    simp only [sym,ite_eq_right known] at test
    have good := (Bool.and_eq_true_iff.mp test).1
    simpa [m] using good

theorem ordinaryPart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (focus : Focus (base r) .StatementListItem y pos false s)
    (origin : Origin (base r) s.tree) (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (mode : Inherit n s.path s.tree) (tag : s.tree.symbol = some k)
    (kind : Ordinary k s.tree) : Part r opts (config r (base r) n) y s := by
  rcases kind with simpleKind|rfl|rfl
  · apply simple focus origin tag simpleKind
    obtain ⟨_,_,_,leaf⟩ := focus.actual tag
    rw [leaf] at origin found mode ⊢
    exact Bodies.simple_children_with ok clean found mode origin simpleKind
  · exact (variablePart ok clean focus tag found mode origin).part
  · exact allLexical ok clean focus tag found mode origin

theorem nested_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n) (test : simpleTree root.tree = true) :
    NestedReady r opts n y root k := by
  intro _ z index s nt below focus origin found mode mem tag other
  rcases simple_kind (below.checked test) tag mem with eq|ordinary
  · exact (other (.inl eq)).elim
  exact ordinaryPart ok clean focus origin found mode tag ordinary

theorem ready_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (_req : Request r n y s k) (_kind : k = .BlockStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : simpleTree s.tree = true) : Ready r opts n y s k :=
  ready_of_nested ok (nested_with ok clean test)

theorem local_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .BlockStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : simpleTree s.tree = true) : Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_with ok req kind clean test)

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (_req : Request r n y s k) (_kind : k = .BlockStatement) (clean : core n = true)
    (test : simpleTree s.tree = true) : Ready r opts n y s k :=
  ready_with ok _req _kind (.of_core clean) test

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .BlockStatement) (clean : core n = true)
    (test : simpleTree s.tree = true) : Local r opts (config r (base r) n) y s :=
  local_with ok req kind (.of_core clean) test

theorem nested_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : core n = true) (test : simpleTree root.tree = true) :
    NestedReady r opts n y root k :=
  nested_with ok (.of_core clean) test

end Ecma262.Runtime.StatementAudit.Blocks

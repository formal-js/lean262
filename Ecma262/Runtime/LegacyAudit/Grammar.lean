module

public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- Only these grammar forms transmit lexical names of a directly
enclosed block or switch. The outer wrappers must be entered without a
current block. A ForInOfStatement refinement can replace just the
assignment target, which does not carry a block declaration. -/
def carriers : List NT := [.StatementList,.StatementListItem,.CaseClauses,.CaseClause,.DefaultClause]
def outer : List NT := [.Script,.ScriptBody,.FunctionBody,.FunctionStatementList,.ConciseBody,
  .AsyncConciseBody,.GeneratorBody,.AsyncGeneratorBody,.AsyncFunctionBody]

def crossing : List NT := [.StatementListItem,.Statement,.BlockStatement,.BreakableStatement,
  .IterationStatement,.WhileStatement,.DoWhileStatement,.WithStatement,.SwitchStatement,
  .LabelledStatement,.LabelledItem,.TryStatement,.Finally,.Catch,.ForStatement,.ForInOfStatement,
  .IfStatement]

def clear (s : Option NT) := !(s.any fun nt => (carriers ++ outer).contains nt)

def fits (nt : NT) (xs : List (Option NT)) : Bool :=
  match nt with
  | .Block => xs == [none,none] || xs == [none,some .StatementList,none]
  | .StatementList => xs == [some .StatementListItem] ||
      xs == [some .StatementList,some .StatementListItem]
  | .CaseBlock =>
    [[none,none],[none,some .CaseClauses,none],[none,some .DefaultClause,none],
      [none,some .CaseClauses,some .DefaultClause,none],
      [none,some .DefaultClause,some .CaseClauses,none],
      [none,some .CaseClauses,some .DefaultClause,some .CaseClauses,none]].contains xs
  | .CaseClauses => xs == [some .CaseClause] || xs == [some .CaseClauses,some .CaseClause]
  | .CaseClause => xs == [none,some .Expression,none] ||
      xs == [none,some .Expression,none,some .StatementList]
  | .DefaultClause => xs == [none,none] || xs == [none,none,some .StatementList]
  | .Catch => xs == [none,some .Block] ||
      xs == [none,none,some .CatchParameter,none,some .Block]
  | .ForStatement => xs.all clear && !xs.contains (some .Initializer)
  | .ForInOfStatement => xs.all clear &&
      (!xs.contains (some .Initializer) || !xs.contains (some .ForDeclaration))
  | _ => !crossing.contains nt || xs.all clear

inductive Form : Node → Prop
  | terminal : Form (.terminal ts)
  | token : Form (.token nt t xs)
  | prod (shape : fits nt (xs.map Node.symbol) = true) (sub : ∀ x ∈ xs, Form x) :
      Form (.production nt ts ρ xs)

private def prepend : Atom → List (List (Option NT)) → List (List (Option NT))
  | .call nt _, xs | .token nt _, xs => xs.map (some nt :: ·)
  | .opt a, xs => xs ++ prepend a xs
  | .word _, xs | .char _, xs | .chars _, xs => xs.map (none :: ·)
  | .noLT, xs | .look _ _, xs => xs

private def signatures : List Atom → List (List (Option NT))
  | [] => [[]]
  | a :: xs => prepend a (signatures xs)

private theorem projected (d : Derivation c g ρ atoms ts rest) :
    d.forest.map Node.symbol ∈ signatures atoms := by
  induction d with
  | done => simp [Derivation.forest,signatures]
  | skip _ ih => rw [signatures,prepend]; exact List.mem_append_left _ ih
  | take _ ih => rw [signatures,prepend]; exact List.mem_append_right _ ih
  | call _ _ _ _ _ _ ih | token _ _ _ ih | word _ _ ih | chars _ _ ih | char _ _ ih =>
    rw [signatures,prepend]
    exact List.mem_map.mpr ⟨_,ih,rfl⟩
  | look _ _ ih | noLT _ _ ih =>
    rw [signatures,prepend]
    exact ih

def monitored : List NT :=
  [.Block,.StatementList,.CaseBlock,.CaseClauses,.CaseClause,.DefaultClause] ++ crossing

private theorem checked (c : Config) : monitored.all (fun nt =>
    (productions c nt).all fun r => (signatures r.rhs).all (fits nt)) = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem local_ok (rule : r ∈ productions c nt)
    (d : Derivation c (productions c) ρ r.rhs ts rest) :
    fits nt (d.forest.map Node.symbol) = true := by
  by_cases m : nt ∈ monitored
  · exact List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (checked c) nt m) r rule) _ (projected d)
  have a : nt ∉ crossing := fun h => m (List.mem_append_right _ h)
  unfold fits; split <;> first | exact False.elim (m (by decide)) | simp [a]

private theorem generated (d : Derivation c (productions c) ρ atoms ts rest) :
    ∀ x ∈ d.forest, Form x := by
  induction d with
  | done => simp [Derivation.forest]
  | skip _ ih | take _ ih | noLT _ _ ih | look _ _ ih => exact ih
  | word _ _ ih | chars _ _ ih | char _ _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .terminal
    exact ih _ m
  | token _ _ _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .token
    exact ih _ m
  | call rule _ sub _ _ below ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact .prod (local_ok rule sub) below
    exact ih _ m

theorem parsed (d : Parse c nt args ts) : Form (root d) := by
  cases d with
  | call rule _ sub _ next =>
    cases next
    exact .prod (local_ok rule sub) (generated sub)

end Ecma262.Runtime.LegacyAudit

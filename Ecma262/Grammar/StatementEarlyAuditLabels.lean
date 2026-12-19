module

public import Ecma262.Grammar.Labels
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Bottom-up calculation of the label obligations a statement leaves to
its enclosing scope. No enclosing context is passed to the calculation.
It compares decoded StringValues, so two spellings of one label agree. -/

namespace Ecma262.Grammar.StatementEarlyAudit
open Labels

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Query where
  | duplicates | breaks | continues | nesting

def Query.check : Query → Check
  | .duplicates => .duplicates
  | .breaks => .breaks
  | .continues => .continues
  | .nesting => .nesting

/-- A continue may require a named enclosing loop, or may also be
satisfied by the labels immediately above the loop being examined.
The latter possibility ends as soon as the direct label chain ends. -/
inductive Need where
  | impossible
  | fresh (name : JSString)
  | active (name : JSString)
  | outerLoop (name : JSString)
  | attachedOrOuter (name : JSString)
  | loop
  | breakable

def Need.holds (s : Context) : Need → Prop
  | .impossible => False
  | .fresh x => x ∉ s.labels
  | .active x => x ∈ s.labels
  | .outerLoop x => x ∈ s.iterations
  | .attachedOrOuter x => x ∈ s.iterations ∨ x ∈ s.labels
  | .loop => s.inIteration = true
  | .breakable => s.inIteration = true ∨ s.inSwitch = true

inductive Edge where
  | same | clear | promote | loop | switch | clearSwitch | named (name : JSString)

def Edge.enter (s : Context) : Edge → Context
  | .same => s
  | .clear => {s with labels := []}
  | .promote => {s with labels := [],iterations := s.iterations ++ s.labels}
  | .loop => {s with inIteration := true}
  | .switch => {s with inSwitch := true}
  | .clearSwitch => {s with labels := [], inSwitch := true}
  | .named x => {s with labels := s.labels ++ [x]}

/-- Pull an unresolved obligation through one enclosing statement.
None means that this statement itself supplies the missing target. -/
def Edge.pull : Edge → Need → Option Need
  | .clearSwitch, .fresh _ | .clear, .fresh _ | .promote, .fresh _ => none
  | .clearSwitch, .active _ | .clear, .active _ | .promote, .active _ => some .impossible
  | .clearSwitch, .attachedOrOuter x | .clear, .attachedOrOuter x => some (.outerLoop x)
  | .promote, .outerLoop x => some (.attachedOrOuter x)
  | .named x, .fresh y => some (if y = x then .impossible else .fresh y)
  | .named x, .active y => if y = x then none else some (.active y)
  | .named x, .attachedOrOuter y => if y = x then none else some (.attachedOrOuter y)
  | .loop, .loop | .loop, .breakable | .switch, .breakable | .clearSwitch, .breakable => none
  | _, other => some other

theorem Edge.correct (e : Edge) (s : Context) (d : Need) :
    (∀ v ∈ e.pull d, Need.holds s v) ↔ Need.holds (e.enter s) d := by
  cases e <;> cases d <;> simp [Edge.pull,Edge.enter,Need.holds]
  all_goals grind only [Need.holds]

def Satisfied (s : Context) (ds : List Need) : Prop := ∀ d ∈ ds, Need.holds s d

theorem pull_all (s : Context) (e : Edge) (ds : List Need) :
    Satisfied s (ds.filterMap e.pull) ↔ Satisfied (e.enter s) ds := by
  constructor
  · intro ok d mem
    apply (e.correct s d).mp
    exact fun v hv => ok v (List.mem_filterMap.mpr ⟨d,mem,hv⟩)
  · intro ok v mem
    obtain ⟨d,hd,hv⟩ := List.mem_filterMap.mp mem
    exact (e.correct s d).mpr (ok _ hd) v hv

inductive Rule where
  | stop (needs : List Need := [])
  | through (edge : Edge) (own : List Need := [])

def Rule.collect (children : List (List Need)) : Rule → List Need
  | .stop ds => ds
  | .through e ds => ds ++ children.flatten.filterMap e.pull

def Rule.follows (s : Context) (children : List (Context → Bool)) : Rule → Prop
  | .stop ds => Satisfied s ds
  | .through e ds => Satisfied s ds ∧ children.any (· (e.enter s)) = false

def reset : Query → Edge
  | .continues => .clear
  | _ => .same

def introduce (q : Query) (n : Node) : Rule :=
  match (n.children.find? (·.symbol == some .LabelIdentifier)).bind identifierStringValue with
  | none => .stop [.impossible]
  | some x => .through (.named x) (match q with | .duplicates => [.fresh x] | _ => [])

def transfer (q : Query) (isContinue : Bool) (n : Node) : Rule :=
  let target := n.children.find? (·.symbol == some .LabelIdentifier)
  match q, isContinue with
  | .breaks, false => .stop ((target.bind identifierStringValue).map Need.active).toList
  | .continues, true => .stop ((target.bind identifierStringValue).map Need.outerLoop).toList
  | .nesting, true => .stop [.loop]
  | .nesting, false => .stop (if target.isNone then [.breakable] else [])
  | _, _ => .stop []

def classify (q : Query) (n : Node) : Rule :=
  match n.symbol with
  | some .Script | some .ScriptBody | some .Module | some .ModuleBody | some .ModuleItem
  | some .FunctionBody | some .FunctionStatementList | some .GeneratorBody | some .AsyncFunctionBody
  | some .AsyncGeneratorBody | some .ConciseBody | some .AsyncConciseBody
  | some .ClassStaticBlockBody | some .ClassStaticBlockStatementList
  | some .StatementListItem | some .BlockStatement | some .Block | some .Finally => .through .same
  | some .ModuleItemList | some .StatementList | some .CaseClauses =>
    .through (if n.children.length = 1 then .same else reset q)
  | some .Statement =>
    .through (if n.children.any (·.symbol == some .BlockStatement) then reset q else .same)
  | some .LabelledStatement => introduce q n
  | some .LabelledItem =>
    if n.children.any (·.symbol == some .FunctionDeclaration) then .stop [] else .through .same
  | some .BreakableStatement =>
    .through (match q with
      | .continues => if n.children.any (·.symbol == some .IterationStatement) then .promote else .same
      | _ => .same)
  | some .IterationStatement => .through .loop
  | some .SwitchStatement =>
    .through (match q with | .continues => .clearSwitch | _ => .switch)
  | some .CaseBlock =>
    .through (if n.children.any (·.symbol == some .DefaultClause) then reset q else .same)
  | some .CaseClause | some .DefaultClause | some .TryStatement | some .Catch
  | some .ForInOfStatement | some .IfStatement | some .DoWhileStatement
  | some .WhileStatement | some .ForStatement | some .WithStatement => .through (reset q)
  | some .BreakStatement => transfer q false n
  | some .ContinueStatement => transfer q true n
  | _ => .stop []

def obligations (q : Query) : Node → List Need :=
  Node.fold fun n below => (classify q n).collect below

private theorem none_needed (s : Context) : Satisfied s [] := by simp [Satisfied]

private theorem one_needed (s : Context) (d : Need) : Satisfied s [d] ↔ Need.holds s d := by
  simp [Satisfied]

private theorem jump_rule (q : Query) (s : Context) (n : Node) (cont : Bool) (ps : List (Context → Bool)) :
    jump q.check s cont n = false ↔ (transfer q cont n).follows s ps := by
  unfold jump transfer
  generalize n.children.find? _ = target
  cases target with
  | none => cases q <;> cases cont <;> simp [Query.check,Rule.follows,none_needed,one_needed,Need.holds] <;> grind
  | some y =>
    cases q <;> cases cont <;> cases val : identifierStringValue y <;>
      simp [Query.check,Rule.follows,none_needed,one_needed,Need.holds,val]

private theorem local_iff (n : Node) (s : Context) (q : Query) :
    inspect q.check n s = false ↔
      (classify q n).follows s (n.children.map (inspect q.check)) := by
  unfold classify inspect
  rw [Ecma262.Grammar.Node.fold_eq]
  dsimp only
  simp only [List.length_map]
  generalize n.children.map _ = ps
  generalize n.symbol = tag
  cases tag with
  | none => exact iff_of_true rfl (none_needed s)
  | some nt =>
    cases nt <;> first
      | exact iff_of_true rfl (none_needed s)
      | exact (and_iff_right (none_needed s)).symm
      | exact jump_rule q s n _ _
      | dsimp only
    case LabelledStatement =>
      unfold introduce
      cases eq : n.children.find? _ with
      | none => simp [Rule.follows,one_needed,Need.holds,pure,Id.run]
      | some name =>
        cases q <;> cases decode : identifierStringValue name <;>
          simp [Query.check,badLabel,decode,pure,Rule.follows,one_needed,none_needed,Need.holds,
            Edge.enter,Id.run] <;> split <;> simp_all
    all_goals cases q <;> dsimp only [Query.check,reset,clearPending,illegalBody] <;>
      simp only [Rule.follows,none_needed,true_and,pure,Id.run,Edge.enter,Bool.and_false,
        Bool.false_eq_true,ite_false]
    all_goals split <;> simp_all only [none_needed,true_and,eq_self]

private theorem children (n : Node) (q : Query) (s : Context) (ih :
    ∀ x ∈ n.children, ∀ a, inspect q.check x a = false ↔ Satisfied a (obligations q x)) :
    (n.children.map (inspect q.check)).any (· s) = false ↔
      Satisfied s (n.children.map (obligations q)).flatten := by
  simp only [List.any_eq_false,List.mem_map,Bool.not_eq_true]
  constructor
  · intro ok d mem
    obtain ⟨_,nodes,contains⟩ := List.mem_flatten.mp mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp nodes
    exact (ih x h s).mp (ok _ ⟨x,h,rfl⟩) d contains
  · rintro ok _ ⟨x,h,rfl⟩
    apply (ih x h s).mpr
    exact fun d mem => ok d (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,mem⟩)

/-- Exact through arbitrary statement nesting, for all inherited
sets of names and all switch/loop contexts. -/
theorem obligations_iff (n : Node) (q : Query) (s : Context) :
    inspect q.check n s = false ↔ Satisfied s (obligations q n) := by
  induction n using Supplemental.childrenInduction generalizing s with
  | step n ih =>
    rw [local_iff]
    unfold obligations
    rw [Ecma262.Grammar.Node.fold_eq]
    cases classify q n with
    | stop ds => rfl
    | through e ds =>
      rw [Rule.follows,Rule.collect,children n q _ ih]
      change (_ ∧ Satisfied _ (n.children.map (obligations q)).flatten) ↔
        Satisfied _ (ds ++ (n.children.map (obligations q)).flatten.filterMap e.pull)
      rw [← pull_all]
      simp only [Satisfied,List.forall_mem_append]

def closed (q : Query) (n : Node) : Prop :=
  ∀ d ∈ obligations q n, ∃ x, d = .fresh x

theorem closed_iff (n : Node) (q : Query) :
    inspect q.check n {} = false ↔ closed q n := by
  rw [obligations_iff]
  have empty (d : Need) : Need.holds {} d ↔ ∃ x, d = .fresh x := by
    cases d <;> simp [Need.holds]
  simp only [closed,Satisfied,empty]

theorem valid_labels (n : Node) :
    validLabels n = true ↔ ∀ q, closed q n := by
  simp only [validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,Bool.and_eq_true,Bool.not_eq_true',← closed_iff]
  constructor
  · rintro ⟨⟨⟨dup,br⟩,ct⟩,nest⟩ q
    cases q <;> assumption
  · exact fun h => ⟨⟨⟨h .duplicates,h .breaks⟩,h .continues⟩,h .nesting⟩

end Ecma262.Grammar.StatementEarlyAudit

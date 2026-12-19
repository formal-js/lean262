module

public import Ecma262.Grammar.Labels
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar Labels

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The three SDOs use two different meanings of labelSet. Active
labels remain available to break until their statement ends. Only
pending labels may be added to iterationSet at the next loop. -/
structure Scope where
  active : List JSString := []
  pending : List JSString := []
  iterations : List JSString := []
  loop : Bool := false
  switch : Bool := false

def Scope.enter (s : Scope) (label : JSString) : Scope :=
  {s with active := s.active ++ [label], pending := s.pending ++ [label]}

def Scope.clear (s : Scope) : Scope := {s with pending := []}

def Scope.promote (s : Scope) : Scope :=
  {s.clear with iterations := s.iterations ++ s.pending}

def Scope.project (s : Scope) : Check → Context
  | .continues => ⟨s.pending,s.iterations,s.loop,s.switch⟩
  | _ => ⟨s.active,[],s.loop,s.switch⟩

inductive Route where
  | stop (result : Bool)
  | next (scope : Scope)

/-- A single descent dictated by a production. A failure stops this
branch. Siblings inherit the same scope, so labels are never visible
to a later StatementListItem. -/
def route (check : Check) (s : Scope) (node : Node) : Route :=
  match node.symbol with
  | some .Script | some .ScriptBody | some .Module | some .ModuleBody | some .ModuleItem
         | some .FunctionBody | some .FunctionStatementList | some .GeneratorBody
         | some .AsyncFunctionBody | some .AsyncGeneratorBody | some .ConciseBody | some .AsyncConciseBody
         | some .ClassStaticBlockBody | some .ClassStaticBlockStatementList
         | some .StatementListItem | some .BlockStatement | some .Block | some .Finally => .next s
  | some .ModuleItemList | some .StatementList | some .CaseClauses =>
    .next (if node.children.length = 1 then s else s.clear)
  | some .Statement =>
    .next (if node.children.any (·.symbol == some .BlockStatement) then s.clear else s)
  | some .LabelledStatement =>
    match node.children.find? (·.symbol == some .LabelIdentifier) with
    | none => .stop true
    | some name =>
      if badLabel check name then .stop true
      else match identifierStringValue name with
        | none => .stop true
        | some label =>
          match check with
          | .duplicates => if s.active.contains label then .stop true else .next (s.enter label)
          | _ => .next (s.enter label)
  | some .LabelledItem =>
    if node.children.any (·.symbol == some .FunctionDeclaration) then
      match check with
      | .syntax cfg => .stop (!cfg.annexB || cfg.strict || cfg.moduleGoal)
      | _ => .stop false
    else .next s
  | some .BreakableStatement =>
    .next (if node.children.any (·.symbol == some .IterationStatement) then s.promote else s)
  | some .IterationStatement => .next {s with loop := true}
  | some .SwitchStatement => .next {s.clear with switch := true}
  | some .CaseBlock =>
    .next (if node.children.any (·.symbol == some .DefaultClause) then s.clear else s)
  | some .CaseClause | some .DefaultClause | some .TryStatement | some .Catch => .next s.clear
  | some .ForInOfStatement =>
    if !node.children.any (·.symbol == some .Initializer) && illegalBody check node then
      .stop true else .next s.clear
  | some .IfStatement | some .DoWhileStatement | some .WhileStatement | some .ForStatement =>
    if illegalBody check node then .stop true else .next s.clear
  | some .WithStatement =>
    match check with
    | .syntax cfg =>
      if cfg.strict || cfg.moduleGoal || illegalBody check node then .stop true else .next s.clear
    | _ => .next s.clear
  | some .BreakStatement => .stop (jump check (s.project check) false node)
  | some .ContinueStatement => .stop (jump check (s.project check) true node)
  | _ => .stop false

def Route.result (q : Check) (below : List (Context → Bool)) : Route → Bool
  | .stop flag => flag
  | .next s => below.any (· (s.project q))

theorem inspect_once (q : Check) (node : Node) (s : Scope) :
    inspect q node (s.project q) =
      (route q s node).result q (node.children.map (inspect q)) := by
  unfold inspect route
  rw [Ecma262.Grammar.Node.fold_eq]
  dsimp only
  simp only [List.length_map]
  generalize node.symbol = tag
  generalize node.children.map _ = below
  cases tag with
  | none => rfl
  | some nt =>
    cases nt <;> try rfl
    all_goals dsimp only
    all_goals cases q <;> try rfl
    all_goals dsimp only [Scope.project,Scope.clear,Scope.promote,Scope.enter,clearPending,Id.run,pure]
    repeat' first | rfl | split | contradiction
    all_goals simp_all [Route.result,Scope.project,badLabel]
    split <;> rfl


/-- A path to the first local error on some branch. Indices count
terminal children as well, as in the compiler's source positions. -/
inductive Violation (q : Check) : Scope → Node → List Nat → Prop
  | here (bad : route q scope node = .stop true) : Violation q scope node []
  | descend (step : route q scope node = .next inner) (child : node.children[i]? = some sub)
      (bad : Violation q inner sub path) : Violation q scope node (i::path)

theorem inspect_iff (q : Check) (s : Scope) (node : Node) :
    inspect q node (s.project q) = true ↔ ∃ path, Violation q s node path := by
  induction node using Supplemental.childrenInduction generalizing s with
  | step node ih =>
    rw [inspect_once]
    cases eq : route q s node with
    | stop flag =>
      constructor
      · intro bad
        change flag = true at bad
        exact ⟨[],.here (by rwa [bad] at eq)⟩
      · rintro ⟨_,bad⟩
        cases bad with
        | here localBad => rw [eq] at localBad;cases localBad;rfl
        | descend step => rw [eq] at step;contradiction
    | next inner =>
      simp only [Route.result,List.any_eq_true,List.mem_map]
      constructor
      · rintro ⟨_,⟨child,mem,rfl⟩,bad⟩
        obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
        obtain ⟨path,violation⟩ := (ih child mem inner).mp bad
        exact ⟨_,.descend eq atIndex violation⟩
      · rintro ⟨_,bad⟩
        cases bad with
        | here localBad => rw [eq] at localBad;contradiction
        | @descend _ _ _ _ sub path step atIndex violation =>
          rw [eq] at step
          cases step
          have mem := List.mem_of_getElem? atIndex
          exact ⟨_,⟨_,mem,rfl⟩,(ih _ mem _).mpr ⟨path,violation⟩⟩

theorem duplicates (tree : Node) (active : List JSString) :
    containsDuplicateLabels tree active = true ↔
      ∃ path, Violation .duplicates {active} tree path :=
  inspect_iff _ {active} _

theorem breaks (tree : Node) (active : List JSString) :
    containsUndefinedBreakTarget tree active = true ↔
      ∃ path, Violation .breaks {active} tree path :=
  inspect_iff _ {active} _

theorem continues (tree : Node) (iterations pending : List JSString) :
    containsUndefinedContinueTarget tree iterations pending = true ↔
      ∃ path, Violation .continues {iterations,pending} tree path :=
  inspect_iff _ {iterations,pending} _

def Clean (cfg : Config) (node : Node) : Prop :=
  ∀ q ∈ [Check.duplicates,.breaks,.continues,.nesting,.syntax cfg], ∀ path, ¬ Violation q {} node path

theorem clean_iff (cfg : Config) (node : Node) : validLabelsFor cfg node = true ↔ Clean cfg node := by
  have valid (q : Check) : inspect q node {} = false ↔ ∀ path, ¬ Violation q {} node path := by
    rw [← Bool.not_eq_true,← not_exists]
    have eq : ({} : Scope).project q = {} := by cases q <;> rfl
    exact not_congr (by simpa only [eq] using inspect_iff q {} node)
  simp [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,valid,Clean,and_assoc]

end Ecma262.Runtime.LabelAudit

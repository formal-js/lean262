module

public import Ecma262.Grammar.Declarations

@[expose] public section

namespace Ecma262.Grammar.LegacyFunctions

/-- Declaration identity is a tree path, not a name or source spelling.
Paths use the same leaf-first indices as the syntax translator. -/
structure Site where
  path : List Nat
  name : JSString
  deriving DecidableEq

/-- Block and switch early errors. A duplicate group is allowed only
when every contributing declaration is an ordinary FunctionDeclaration
and the legacy exception applies to this non-strict block. -/
def validBlock (tree : Node) (legacy : Bool) : ModuleResult Bool := do
  let lexical ← lexicallyDeclaredNames tree
  let vars ← varDeclaredNames tree
  if lexical.any vars.contains then return false
  if lexical.Nodup then return true
  unless legacy do return false
  for decl in ← lexicallyScopedDeclarations tree do
    if decl.symbol != some .FunctionDeclaration then
      if (← boundNames decl).any (fun name => lexical.count name > 1) then return false
  return true

/-- The constraints seen by a hypothetical VariableStatement. The
innermost lexical list belongs to one Block or an entire CaseBlock.
The outer list also includes lexical loop headers and binding-pattern
catch parameters. Script and function top-level hoistable declarations
are var-scoped, so they do not enter that list. -/
structure Scope where
  outer : List JSString
  current : Option (List JSString) := none

def Scope.allNames (s : Scope) := s.outer ++ s.current.getD []

/-- On an early-error-free input, replacing just this declaration removes
one lexical occurrence at its own level. The new var crosses all enclosing
statement scopes, ending at the same script, eval or function boundary.
Removing the declaration cannot introduce a lexical duplicate. The new
overlaps with VarDeclaredNames are the only new early errors. -/
def Scope.allows (s : Scope) (name : JSString) : Bool :=
  match s.current with
  | none => false
  | some names => !((names.erase name).contains name || s.outer.contains name)

theorem replacement_condition (outer names : List JSString) (name : JSString) :
    Scope.allows ⟨outer,some names⟩ name = true ↔
      name ∉ names.erase name ∧ name ∉ outer := by
  simp [Scope.allows]

/-- For any number of crossed scopes, the compressed blocker list gives
the same decision as checking every lexical/var disjointness condition
after the hypothetical replacement. Each enclosing scope retains its own
pre-existing VarDeclaredNames, including declarations outside the block. -/
theorem replacement_disjointness (lexical vars : List JSString) (name : JSString)
    (crossed : List (List JSString × List JSString))
    (directOK : ∀ n ∈ vars, n ∉ lexical)
    (outerOK : ∀ s ∈ crossed, ∀ n ∈ s.2, n ∉ s.1) :
    Scope.allows ⟨crossed.flatMap Prod.fst,some lexical⟩ name = true ↔
      (∀ n ∈ name :: vars, n ∉ lexical.erase name) ∧
      (∀ s ∈ crossed, ∀ n ∈ name :: s.2, n ∉ s.1) := by
  rw [replacement_condition]
  constructor
  · rintro ⟨own,outer⟩
    constructor
    · intro n mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact own
      · exact fun bad => directOK n old (List.mem_of_mem_erase bad)
    · intro s scope n mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact fun bad => outer (List.mem_flatMap.mpr ⟨s,scope,bad⟩)
      · exact outerOK s scope n old
  · rintro ⟨own,outer⟩
    refine ⟨own name (.head _),?_⟩
    intro bad
    obtain ⟨s,scope,found⟩ := List.mem_flatMap.mp bad
    exact outer s scope name (.head _) found

def test (decl : Node) (path : List Nat) (scope : Scope) : ModuleResult (List Site) := do
  let [name] ← boundNames decl | ModuleNames.invalid decl
  return if scope.allows name then [⟨path,name⟩] else []

def find (tree : Node) (nt : NT) : Option Node :=
  tree.children.find? (·.symbol == some nt)

/-- CatchParameter : BindingIdentifier has the Annex B var exception.
A pattern, even a pattern binding only one name, has no such exception. -/
def restrictions (legacyCatch : Bool) (node : Node) : ModuleResult (List JSString) := do
  match node.symbol with
  | some .Catch =>
    let some param := find node .CatchParameter | return []
    if legacyCatch && (find param .BindingIdentifier).isSome then return []
    boundNames param
  | some .ForStatement =>
    let some header := find node .LexicalDeclaration | return []
    boundNames header
  | some .ForInOfStatement =>
    let some header := find node .ForDeclaration | return []
    boundNames header
  | _ => return []

abbrev Walk := List Nat → Scope → ModuleResult (List Site)

/-- Visit statement-bearing paths in source order. Do not descend into
expressions, other declarations, nested function bodies or class static
blocks. These are outside Contains for a Block/CaseClause/DefaultClause
of the current code. An Annex B if arm acts as a singleton block while
retaining the path of its original FunctionDeclaration. -/
def walk (legacyCatch : Bool) (node : Node) (below : List Walk) : Walk := fun path scope => do
  let descend := fun (next : Scope) => do
    let lists ← below.zipIdx.mapM fun (visit,i) => visit (i :: path) next
    return lists.flatten
  match node with
  | .production .StatementListItem _ _ [.production .Declaration _ _
      [.production .HoistableDeclaration _ _ [decl@(.production .FunctionDeclaration ..)]]] =>
    if scope.current.isNone then return []
    test decl (0 :: 0 :: 0 :: path) scope
  | .production .Block .. | .production .CaseBlock .. =>
    descend ⟨scope.allNames,some (← lexicallyDeclaredNames node)⟩
  | .production .IfStatement .. =>
    let lists ← (node.children.zip below).zipIdx.mapM fun ((child,visit),i) => do
      if child.symbol == some .FunctionDeclaration then
        test child (i :: path) ⟨scope.allNames,some (← boundNames child)⟩
      else visit (i :: path) scope
    return lists.flatten
  | .production .Catch .. | .production .ForStatement .. | .production .ForInOfStatement .. =>
    descend {scope with outer := scope.outer ++ (← restrictions legacyCatch node)}
  | .production nt .. =>
    match nt with
    | .Script | .ScriptBody | .FunctionBody | .FunctionStatementList
    | .ConciseBody | .AsyncConciseBody | .GeneratorBody | .AsyncGeneratorBody
    | .AsyncFunctionBody | .StatementList | .StatementListItem | .Statement
    | .BlockStatement | .BreakableStatement | .IterationStatement | .WhileStatement
    | .DoWhileStatement | .WithStatement | .SwitchStatement | .CaseClauses
    | .CaseClause | .DefaultClause | .LabelledStatement | .LabelledItem
    | .TryStatement | .Finally => descend scope
    | _ => return []
  | _ => return []

/-- Candidates for the three web-compatibility insertion points. The
caller checks non-strict web mode. Parameter names (in function code)
and existing runtime environment records are checked at instantiation. -/
def candidates (tree : Node) (basePath : List Nat := []) (legacyCatch : Bool := true) :
    ModuleResult (List Site) := do
  let outer ← lexicallyDeclaredNames tree
  tree.fold (walk legacyCatch) basePath ⟨outer,none⟩

end Ecma262.Grammar.LegacyFunctions

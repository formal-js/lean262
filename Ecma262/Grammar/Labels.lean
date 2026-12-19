module

public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Grammar

/-- Only a decodable label can exceed the String range. Keep malformed
escapes on the syntax-error path. -/
def StatementErrors.oversizedLabel (tree : Node) : Bool :=
  tree.fold fun node below =>
    match node with
    | .production .LabelIdentifier .. =>
      (identifierCodePoints node).isSome && (identifierStringValue node).isNone
    | _ => below.any id

/-- Only a chain of labels may intervene between the statement and the
function declaration. In particular the search stops at a block. -/
def isLabelledFunction (stmt : Node) : Bool :=
  stmt.fold fun node below =>
    match node.symbol with
    | some .Statement | some .LabelledStatement => below.any id
    | some .LabelledItem =>
      node.children.any (·.symbol == some .FunctionDeclaration) || below.any id
    | _ => false

namespace Labels

inductive Check where
  | duplicates | breaks | continues | nesting
  | syntax (cfg : Config)

structure Context where
  labels : List JSString := []
  iterations : List JSString := []
  inIteration : Bool := false
  inSwitch : Bool := false

def clearPending (check : Check) (ctx : Context) : Context :=
  match check with
  | .continues => {ctx with labels := []}
  | _ => ctx

def illegalBody (check : Check) (node : Node) : Bool :=
  match check with
  | .syntax _ =>
    node.children.any fun n => n.symbol == some .Statement && isLabelledFunction n
  | _ => false

def badLabel (check : Check) (name : Node) : Bool :=
  match check with
  | .syntax cfg => !validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal name
  | _ => false

def jump (check : Check) (ctx : Context) (isContinue : Bool) (node : Node) : Bool :=
  let target := node.children.find? (·.symbol == some .LabelIdentifier)
  match check with
  | .nesting =>
    if isContinue then !ctx.inIteration
    else target.isNone && !ctx.inIteration && !ctx.inSwitch
  | .syntax _ => target.any (badLabel check)
  | .breaks => !isContinue && target.any fun name =>
      (identifierStringValue name).any (fun label => !ctx.labels.contains label)
  | .continues => isContinue && target.any fun name =>
      (identifierStringValue name).any (fun label => !ctx.iterations.contains label)
  | .duplicates => false

/-- The fold returns a predicate awaiting its inherited label sets. Only
statement-bearing productions propagate it. Declarations, expressions and
module imports/exports therefore cannot leak jumps across scope boundaries.
The same label list represents active labels in the first two SDOs, but
only pending labels in ContainsUndefinedContinueTarget. -/
def inspect (check : Check) (tree : Node) : Context → Bool :=
  tree.fold fun node below ctx => Id.run do
    let visit := fun (s : Context) => below.any (fun f => f s)
    let cleared := clearPending check ctx
    let some nt := node.symbol | return false
    match nt with
    | .Script | .ScriptBody | .Module | .ModuleBody | .ModuleItem
    | .FunctionBody | .FunctionStatementList | .GeneratorBody
    | .AsyncFunctionBody | .AsyncGeneratorBody | .ConciseBody | .AsyncConciseBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList
    | .StatementListItem | .BlockStatement | .Block | .Finally =>
      return visit ctx
    | .ModuleItemList | .StatementList | .CaseClauses =>
      return visit (if below.length = 1 then ctx else cleared)
    | .Statement =>
      return visit (if node.children.any (·.symbol == some .BlockStatement) then cleared else ctx)
    | .LabelledStatement =>
      let some name := node.children.find? (·.symbol == some .LabelIdentifier) | return true
      if badLabel check name then return true
      let some label := identifierStringValue name | return true
      if let .duplicates := check then
        if ctx.labels.contains label then return true
      return visit {ctx with labels := ctx.labels ++ [label]}
    | .LabelledItem =>
      if node.children.any (·.symbol == some .FunctionDeclaration) then
        if let .syntax cfg := check then return !cfg.annexB || cfg.strict || cfg.moduleGoal
        return false
      return visit ctx
    | .BreakableStatement =>
      if let .continues := check then
        if node.children.any (·.symbol == some .IterationStatement) then
          return visit {cleared with iterations := ctx.iterations ++ ctx.labels}
      return visit ctx
    | .IterationStatement => return visit {ctx with inIteration := true}
    | .SwitchStatement => return visit {cleared with inSwitch := true}
    | .CaseBlock =>
      return visit (if node.children.any (·.symbol == some .DefaultClause) then cleared else ctx)
    | .CaseClause | .DefaultClause | .TryStatement | .Catch => return visit cleared
    | .ForInOfStatement =>
      -- The nine main-body alternatives list the IsLabelledFunction
      -- early error. The additional Annex B production with an Initializer
      -- specifies the three label SDOs but adds no such early error.
      if !node.children.any (·.symbol == some .Initializer) && illegalBody check node then
        return true
      return visit cleared
    | .IfStatement | .DoWhileStatement | .WhileStatement | .ForStatement =>
      if illegalBody check node then return true
      return visit cleared
    | .WithStatement =>
      if let .syntax cfg := check then
        if cfg.strict || cfg.moduleGoal || illegalBody check node then return true
      return visit cleared
    | .BreakStatement => return jump check ctx false node
    | .ContinueStatement => return jump check ctx true node
    | _ => return false

end Labels

def containsDuplicateLabels (tree : Node) (labelSet : List JSString) : Bool :=
  Labels.inspect .duplicates tree { labels := labelSet }

def containsUndefinedBreakTarget (tree : Node) (labelSet : List JSString) : Bool :=
  Labels.inspect .breaks tree { labels := labelSet }

def containsUndefinedContinueTarget (tree : Node) (iterationSet labelSet : List JSString) : Bool :=
  Labels.inspect .continues tree { iterations := iterationSet, labels := labelSet }

/-- Validate one enclosing statement scope. Nested functions and static
initialization blocks are checked separately, each starting with empty sets. -/
def validLabels (tree : Node) : Bool :=
  !containsDuplicateLabels tree [] && !containsUndefinedBreakTarget tree [] &&
  !containsUndefinedContinueTarget tree [] [] && !Labels.inspect .nesting tree {}

/-- Additionally apply the early errors that depend on strictness and the
host's support for Annex B labelled function declarations. -/
def validLabelsFor (cfg : Config) (tree : Node) : Bool :=
  validLabels tree && !Labels.inspect (.syntax cfg) tree {}

theorem Labels.clearPending_inIteration {allow : Bool} {l : Labels.Context} (q : Labels.Check)
    (h : allow = true → l.inIteration = true) :
    allow = true → (Labels.clearPending q l).inIteration = true := by
  cases q <;> exact h

end Ecma262.Grammar

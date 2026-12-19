module

public import Ecma262.Grammar.ExpressionErrors
public import Ecma262.Grammar.LegacyFunctions

@[expose] public section

namespace Ecma262.Grammar

namespace StatementErrors
open ModuleNames

def letName : JSString := ⟨[108,101,116],by decide⟩

def direct (tree : Node) (nt : NT) : Option Node :=
  tree.children.find? (·.symbol == some nt)

/-- Only direct declarations of this StatementList contribute.
Statements, including nested blocks and loops, return false. -/
def containsUsing (tree : Node) : Bool :=
  tree.fold fun node below =>
    match node.symbol with
    | some .StatementList | some .StatementListItem | some .Declaration
    | some .LexicalDeclaration => below.any id
    | some .UsingDeclaration | some .AwaitUsingDeclaration => true
    | _ => false

def validLexicalNames (names : List JSString) : Bool :=
  !names.contains letName && decide names.Nodup

/-- Stop at each LexicalBinding. Bindings inside an initializer or inside
the pattern belong to separate productions. -/
def missingInitializer (list : Node) : Bool :=
  list.fold fun node below =>
    match node with
    | .production .BindingList .. => below.any id
    | .production .LexicalBinding _ _ [.production .BindingIdentifier ..] => true
    | _ => false

def checkLexical (node : Node) : ModuleResult Unit := do
  let declaration := match node with
    | .production .LexicalDeclaration _ _ [inner] => inner
    | _ => node
  if (direct declaration .CoverAwaitExpressionAndAwaitUsingDeclarationHead).isSome then
    return ← invalid declaration
  let some bindings := direct declaration .BindingList | invalid declaration
  unless validLexicalNames (← boundNames bindings) do throw .syntaxError
  if (← isConstantDeclaration declaration) && missingInitializer bindings then
    throw .syntaxError

/-- No duplicate-name restriction applies across the entries of a
VariableDeclarationList. A pattern still requires an initializer by
the grammar, and every BindingIdentifier has its own early errors. -/
def checkVariable (node : Node) : ModuleResult Unit := do
  match node with
  | .production .VariableDeclaration _ _ [.production .BindingIdentifier ..]
  | .production .VariableDeclaration _ _ [.production .BindingIdentifier ..,.production .Initializer ..]
  | .production .VariableDeclaration _ _ [.production .BindingPattern ..,.production .Initializer ..] =>
    discard <| boundNames node
  | _ => invalid node

/-- The catch environment extension exempts only CatchParameter :
BindingIdentifier from *var* conflicts. A one-name pattern still obeys
the main rule, and lexical conflicts are never exempt. -/
def checkCatch (legacyCatch : Bool) (node : Node) : ModuleResult Unit := do
  match node with
  | .production .Catch _ _ [_,.production .Block ..] => return ()
  | .production .Catch _ _ [_,_,param@(.production .CatchParameter ..),_,block@(.production .Block ..)] =>
    let names ← boundNames param
    unless names.Nodup do throw .syntaxError
    if names.any (← lexicallyDeclaredNames block).contains then throw .syntaxError
    if legacyCatch && (direct param .BindingIdentifier).isSome then return ()
    if names.any (← varDeclaredNames block).contains then throw .syntaxError
  | _ => invalid node

/-- Annex B's additional production has a direct BindingIdentifier and
Initializer. The standard var alternatives have a ForBinding instead. -/
structure InitializedForIn where
  identifier : Node
  initializer : Node
  expression : Node
  statement : Node

def initializedForIn? (node : Node) : Option InitializedForIn := do
  let .production .ForInOfStatement _ _
      [f,lp,v,id@(.production .BindingIdentifier ..),init@(.production .Initializer ..),
       op,expr@(.production .Expression ..),rp,stmt@(.production .Statement ..)] := node | none
  guard (Supplemental.terminal f [102,111,114] && Supplemental.terminal lp [40] &&
    Supplemental.terminal v [118,97,114] && Supplemental.terminal op [105,110] &&
    Supplemental.terminal rp [41])
  return ⟨id,init,expr,stmt⟩

def checkForInInitializer (cfg : Config) (node : Node) : ModuleResult Unit := do
  let some head := initializedForIn? node | invalid node
  unless cfg.annexB && !cfg.strict && !cfg.moduleGoal do throw .syntaxError
  unless validIdentifier false false head.identifier do throw .syntaxError

def checkIteration (cfg : Config) (webCompat : Bool) (node : Node) : ModuleResult Unit := do
  let loop := match node with
    | .production .IterationStatement _ _ [child] => child
    | _ => node
  let some body := direct loop .Statement | invalid loop
  -- The Annex B addition does not extend the IsLabelledFunction check
  -- that enumerates the nine standard ForInOfStatement alternatives.
  if (direct loop .Initializer).isSome then return ← checkForInInitializer cfg loop
  if isLabelledFunction body then throw .syntaxError
  match loop.symbol with
  | some .DoWhileStatement | some .WhileStatement => return ()
  | some .ForStatement =>
    if let some header := direct loop .LexicalDeclaration then
      checkLexical header
      if (← boundNames header).any (← varDeclaredNames body).contains then throw .syntaxError
  | some .ForInOfStatement =>
    if let some declaration := direct loop .ForDeclaration then
      let names ← boundNames declaration
      unless validLexicalNames names do throw .syntaxError
      if names.any (← varDeclaredNames body).contains then throw .syntaxError
    unless validExpressionNode (cfg.strict || cfg.moduleGoal) cfg.moduleGoal webCompat loop do
      throw .syntaxError
  | _ => invalid loop

/-- Annex B.3 treats each direct FunctionDeclaration in an if arm
as its own singleton block. Each lexical name must exist, even for
an unselected arm. Equal names in different arms do not collide. -/
def syntheticBlocks (node : Node) : ModuleResult Unit := do
  for child in node.children do
    if child.symbol == some .FunctionDeclaration then
      let [_] ← boundNames child | ModuleNames.invalid child

theorem syntheticBlocks_names (node : Node) :
    syntheticBlocks node = .ok () ↔
      ∀ child ∈ node.children, child.symbol = some .FunctionDeclaration →
        ∃ name, boundNames child = .ok [name] := by
  unfold syntheticBlocks
  generalize node.children = xs
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    simp only [List.forIn_cons,List.forall_mem_cons]
    by_cases decl : x.symbol = some .FunctionDeclaration
    · simp only [decl,beq_self_eq_true,ite_true,true_implies]
      cases eq : boundNames x with
      | error err => exact ⟨(fun h => nomatch h),fun ⟨⟨_,h⟩,_⟩ => nomatch h⟩
      | ok names =>
        rcases names with _ | ⟨name,_ | rest⟩
        · exact ⟨(fun h => nomatch h),fun ⟨⟨_,h⟩,_⟩ => nomatch h⟩
        · exact ⟨fun h => ⟨⟨_,rfl⟩,ih.mp h⟩,fun h => ih.mpr h.2⟩
        · exact ⟨(fun h => nomatch h),fun ⟨⟨_,h⟩,_⟩ => nomatch h⟩
    · have neq : (x.symbol == some .FunctionDeclaration) = false := by simp [decl]
      simp only [neq,Bool.false_eq_true,decl,ite_false,false_implies,true_and]
      exact ih

end StatementErrors

open StatementErrors in
/-- Local checks at a statement or declaration production. The host
options for call targets and catch variables are independent. -/
def validStatementNode (cfg : Config) (webCompat legacyCatch : Bool) (node : Node) :
    ModuleResult Unit := do
  let strict := cfg.moduleGoal || cfg.strict
  let legacy := !strict && cfg.annexB
  match node.symbol with
  | some .ForInOfStatement | some .ForStatement | some .DoWhileStatement | some .WhileStatement =>
    checkIteration cfg webCompat node
  | some .Catch => checkCatch legacyCatch node
  | some .LexicalDeclaration | some .UsingDeclaration | some .AwaitUsingDeclaration =>
    checkLexical node
  | some .VariableDeclaration => checkVariable node
  | some .BindingIdentifier | some .LabelIdentifier =>
    unless validIdentifier strict cfg.moduleGoal node do throw .syntaxError
  | some .WithStatement =>
    if strict || (direct node .Statement).any isLabelledFunction then throw .syntaxError
  | some .LabelledItem =>
    if (direct node .FunctionDeclaration).isSome && !legacy then throw .syntaxError
  | some .IfStatement =>
    if (direct node .FunctionDeclaration).isSome && !legacy then throw .syntaxError
    if node.children.any (fun n => n.symbol == some .Statement && isLabelledFunction n) then
      throw .syntaxError
  | some .Block | some .CaseBlock =>
    unless ← LegacyFunctions.validBlock node legacy do throw .syntaxError
  | some .CaseClause | some .DefaultClause | some .ScriptBody =>
    if (direct node .StatementList).any containsUsing then throw .syntaxError
  | _ => pure ()

/-- The nonterminals whose nodes `validStatementNode` checks. -/
def stmtChecked : NT → Bool
  | .ForInOfStatement | .ForStatement | .DoWhileStatement | .WhileStatement | .Catch
  | .LexicalDeclaration | .UsingDeclaration | .AwaitUsingDeclaration | .VariableDeclaration
  | .BindingIdentifier | .LabelIdentifier | .WithStatement | .LabelledItem | .IfStatement
  | .Block | .CaseBlock | .CaseClause | .DefaultClause | .ScriptBody => true
  | _ => false

/-- Whether `validStatementNode` needs to inspect a node. It depends only
on the node's nonterminal, so it evaluates once per nonterminal. -/
def stmtGuard : Node → Bool
  | .production nt .. | .token nt .. => stmtChecked nt
  | .terminal _ => false

@[simp] theorem stmtGuard_production {nt : NT} {ts : Stream} {ρ : Env} {ns : List Node} :
    stmtGuard (.production nt ts ρ ns) = stmtChecked nt := rfl

theorem validStatementNode_unguarded {cfg : Config} {webCompat legacyCatch : Bool} {node : Node}
    (h : stmtGuard node = false) : validStatementNode cfg webCompat legacyCatch node = .ok () := by
  unfold validStatementNode
  cases node with
  | terminal => rfl
  | token nt | production nt =>
    simp only [Node.symbol]
    split <;> simp_all [stmtGuard,stmtChecked] <;> rfl

theorem stmtGuard_of_error {cfg : Config} {webCompat legacyCatch : Bool} {node : Node} {e}
    (h : validStatementNode cfg webCompat legacyCatch node = .error e) : stmtGuard node = true := by
  cases g : stmtGuard node
  · rw [validStatementNode_unguarded g] at h; cases h
  · rfl

/-- Validate statement scopes of a complete parse. Jump targets restart
in each function and static block. Unresolved supplemental grammars
require a witness before the displaced subtrees can be checked. -/
def validStatements (cfg : Config) (webCompat legacyCatch : Bool) (tree : Node) :
    ModuleResult Unit := do
  let tree := normalizeEquivalentCovers tree
  unless fullyRefined tree do return ← ModuleNames.invalid tree
  let outer := cfg.strict || cfg.moduleGoal || hasUseStrictDirective tree
  forEachWithMode outer tree fun strict node => do
    let localCfg := {cfg with strict}
    validStatementNode localCfg webCompat legacyCatch node
    match node.symbol with
    | some .IfStatement => StatementErrors.syntheticBlocks node
    | some .ScriptBody | some .ModuleBody | some .FunctionBody | some .ClassStaticBlockBody =>
      unless validLabelsFor localCfg node do
        if StatementErrors.oversizedLabel node then throw .stringLimit
        else throw .syntaxError
    | _ => pure ()

end Ecma262.Grammar

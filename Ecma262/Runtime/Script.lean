module

public import Ecma262.Grammar.StatementErrors
public import Ecma262.Runtime.LegacyFunctions
public import Ecma262.Grammar.Generators
public import Ecma262.Runtime.Yield
public import Ecma262.Runtime.ClassDefinition
public import Ecma262.Grammar.Classes
public import Ecma262.Runtime.RegExp
public import Ecma262.Runtime.Methods
public import Ecma262.Runtime.Destructuring
public import Ecma262.Runtime.Async
public import Ecma262.Runtime.LiteralObjects
public import Ecma262.Runtime.LiteralBounds
public import Ecma262.Runtime.ForIn
public import Ecma262.Runtime.Parameters
public import Ecma262.Runtime.Tail
public import Ecma262.Runtime.IR.Statement

@[expose] public section

namespace Ecma262.Runtime
open Grammar

/-- A lowered statement, declaration or body. The evaluation is data; the
static semantics that the enclosing productions consult are recorded
alongside it. -/
structure ScriptBody where
  code : IR.Stmt
  lexical : List LexicalName := []
  variables : List IR.VarDecl := []
  usingDecl : Bool := false
  freeBreak : Bool := false
  freeContinue : Bool := false
  labelledRun : Option IR.Labelled := none
  legacySites : List Grammar.LegacyFunctions.Site := []
  blockScope : Option (List IR.BlockDecl) := none

/-- The evaluation of a lowered body is the denotation of its code. -/
def ScriptBody.run (s : ScriptBody) (r : Realm) : Statement := s.code.denote r

/-- The code of a lowered body as the runtime uses it. -/
def ScriptBody.denote (s : ScriptBody) (r : Realm) : BodyCode :=
  {run := s.run r, lexical := s.lexical, variables := s.variables.map IR.VarDecl.denote,
   legacySites := s.legacySites}

namespace ScriptSyntax

def blockFunctions (s : ScriptBody) : List IR.BlockDecl :=
  s.variables.filterMap fun d => match d with
    | .function name make => some (.function name make)
    | _ => none

/-- A single declaration is either lexical or hoistable. Lists and
labelled statements carry their own LexicallyScopedDeclarations view
because top-level variables alone do not determine it. -/
def blockDecls (s : ScriptBody) : List IR.BlockDecl :=
  match s.blockScope with
  | some decls => decls
  | none => s.lexical.map (fun d => .lexical [d.name] d.constant) ++ blockFunctions s

end ScriptSyntax

def ScriptBody.withLabels (s : ScriptBody) (f : IR.Labelled) : ScriptBody :=
  {s with code := .labelled f, labelledRun := some f}

def ScriptBody.withLabel (s : ScriptBody) (name : JSString) : ScriptBody :=
  s.withLabels (.label name (s.labelledRun.getD (.plain s.code)))

def ScriptBody.list (items : List ScriptBody) : ScriptBody :=
  {code := .sequence (items.map ScriptBody.code),
   lexical := items.flatMap ScriptBody.lexical, variables := items.flatMap ScriptBody.variables,
   usingDecl := items.any ScriptBody.usingDecl, freeBreak := items.any ScriptBody.freeBreak,
   freeContinue := items.any ScriptBody.freeContinue,
   blockScope := some (items.flatMap ScriptSyntax.blockDecls)}

def ScriptBody.namesValid (s : ScriptBody) : Bool :=
  let lex := s.lexical.map LexicalName.name
  let vars := s.variables.flatMap IR.VarDecl.names
  decide lex.Nodup && !lex.any vars.contains

def ScriptBody.nested (body : ScriptBody) (code : IR.Stmt) (loopScope : Bool := false) :
    ScriptBody :=
  {code, variables := body.variables, freeBreak := !loopScope && body.freeBreak,
   freeContinue := !loopScope && body.freeContinue}

namespace ScriptSyntax
open Syntax

def labelError (tree : Node) : Syntax.Gap :=
  if StatementErrors.oversizedLabel tree then .stringLimit else .syntaxError

structure Options where
  legacyCallTargets : Bool := false
  legacyCatchVar : Bool := false

abbrev BindingList := List (List JSString × IR.Binding)
inductive Piece where
  | member (m : IR.Member)
  | elements (es : List IR.ClassElement)
  | classTail (heritage : Option IR.Exp) (es : List IR.ClassElement)
  | pattern (item : PatternPiece)
  | substitutions (items : List IR.Exp)
  | template (path : List Nat) (literal : Node) (subs : List IR.Exp)
  | word (text : List Nat)
  | expr (e : Syntax.Expr)
  | part (p : Part)
  | params (items : List Parameter)
  | name (name : JSString)
  | bindings (items : BindingList)
  | body (s : ScriptBody)
  | items (items : List ScriptBody)
  | block (s : ScriptBody) (localNames : List JSString)
  | handler (s : ScriptBody) (param : Option IR.CatchParam)
  | cleanup (s : ScriptBody)
  | forDecl (target : IR.ForTarget)
  | cases (items : List (IR.Exp × ScriptBody))
  | defaultClause (s : ScriptBody)
  | caseBlock (combined : ScriptBody) (cases : IR.Cases)

def ofPart : Part → Piece
  | .word w => .word w
  | .expression x => .expr x
  | p => .part p

def toPart : Piece → Translation Part
  | .word w => .ok (.word w)
  | .expr x => .ok (.expression x)
  | .part p => .ok p
  | _ => .error (.unsupported none)

def asPattern : Piece → Translation PatternPiece
  | .pattern p => .ok p
  | .name n => .ok (.part (.name n false))
  | p => return .part (← toPart p)

def parameterProduction (strict : Bool) (nt : NT) (parts : List Piece) :
    Translation Piece := do
  let params ← match nt,parts with
    | .FormalParameters,[] => pure []
    | .ArrowParameters,[.name n] | .AsyncArrowBindingIdentifier,[.name n] =>
      pure [Parameter.mk n none false]
    | .FormalParameter,[.pattern (.element ⟨.bindingName n,init⟩)] => pure [Parameter.mk n init false]
    | .FormalParameter,[.pattern (.element ⟨.binding p,init⟩)] => pure [Parameter.pattern p init false]
    | .FunctionRestParameter,[.pattern (.rest (.bindingName n))] => pure [Parameter.mk n none true]
    | .FunctionRestParameter,[.pattern (.rest (.binding p))] => pure [Parameter.pattern p none true]
    | .FormalParameterList,[.params ps,_,.params qs]
    | .FormalParameters,[.params ps,_,.params qs] => pure (ps ++ qs)
    | .FormalParameters,[.params ps,_] | .ArrowFormalParameters,[_,.params ps,_]
    | .AsyncArrowHead,[_,.params ps] | .ArrowParameters,[.params ps] | .UniqueFormalParameters,[.params ps]
    | .FormalParameterList,[.params ps] | .PropertySetParameterList,[.params ps]
    | .FormalParameters,[.params ps] => pure ps
    | _,_ => throw (.unsupported (some nt))
  if nt == .FormalParameters then
    let trailingComma := match parts with
      | [.params _,.word [44]] => true
      | _ => false
    unless validParameterNames strict false params trailingComma do throw .syntaxError
  else if nt == .PropertySetParameterList || nt == .UniqueFormalParameters ||
      nt == .AsyncArrowHead || nt == .ArrowParameters then
    unless validParameterNames strict true params do throw .syntaxError
  return .params params

def bindingItems (xs : BindingList) : List IR.Binding :=
  xs.map Prod.snd

def lexical (strict : Bool) (keyword : List Nat) (items : BindingList)
    (asynchronous : Bool := false) :
    Translation Piece := do
  let usingDecl := keyword == [117,115,105,110,103]
  let constant := usingDecl || keyword == [99,111,110,115,116]
  let names := items.flatMap Prod.fst
  unless names.Nodup do throw .syntaxError
  let missing := items.any fun item => match item.2 with
    | .identifier _ none => true
    | _ => false
  if names.contains (lit "let") || (constant && missing) then
    throw .syntaxError
  let mode := if asynchronous then some IR.Dispose.async
    else if usingDecl then some IR.Dispose.sync else none
  return .body {code := .lexical strict mode (bindingItems items),
                lexical := names.map (fun n => ⟨n,constant⟩), usingDecl,
                blockScope := some [.lexical names constant]}

def variables (strict : Bool) (items : BindingList) : ScriptBody :=
  {code := .variables strict (bindingItems items),
   variables := items.map (fun x => .binding x.1)}

def blockNames (s : ScriptBody) : List JSString :=
  (blockDecls s).flatMap fun d => match d with
    | .lexical names _ => names
    | .function name _ => [name]

def blockVars (s : ScriptBody) : List IR.VarDecl :=
  s.variables.filter fun d => match d with
    | .function .. => false
    | _ => true

/-- Web-compatible blocks admit duplicate declarations. The flag is read only
for a block that has duplicates, so the lowering of other blocks does not
depend on it. -/
def checkBlock (s : ScriptBody) (legacy : Bool) (_nt : NT) : Translation Piece → Translation Piece :=
  fun result => do
    let names := blockNames s
    if !decide names.Nodup || names.any ((blockVars s).flatMap IR.VarDecl.names).contains then
      unless legacy do throw .syntaxError
    result

theorem checkBlock_legacy (s : ScriptBody) (nt : NT) (result : Translation Piece) :
    checkBlock s true nt result = result := by
  unfold checkBlock
  simp

/-- Web-compatible block function semantics only affect a block's
declarations, so the flag is recorded only for a block that has some. -/
def blockCode (decls : List IR.BlockDecl) (items : List IR.Stmt) (legacy : Bool) : IR.Stmt :=
  .block decls items (!decls.isEmpty && legacy)

theorem blockCode_denote (r : Realm) (decls : List IR.BlockDecl) (items : List IR.Stmt)
    (legacy : Bool) : (blockCode decls items legacy).denote r =
      blockStatement r (decls.map IR.BlockDecl.denote) (items.map (·.denote r)) legacy
        (some (await r)) := by
  cases decls with
  | nil =>
    simp only [blockCode,IR.Stmt.denote,IR.Stmt.denoteAll_eq,List.map_nil]
    exact (IR.block_undeclared r _ _ _).trans (IR.block_undeclared r _ _ _).symm
  | cons =>
    simp only [blockCode,IR.Stmt.denote,IR.Stmt.denoteAll_eq,List.isEmpty_cons,Bool.not_false,
      Bool.true_and]

def block (legacy : Bool) (items : List ScriptBody) : Translation Piece := do
  let s := ScriptBody.list items
  let code := blockCode (blockDecls s) (items.map ScriptBody.code) legacy
  checkBlock s legacy .Block <| pure (.block {s.nested code with variables := blockVars s} (blockNames s))

/-- A web-compatible block is never rejected for its declarations. -/
theorem block_legacy (items : List ScriptBody) :
    block true items =
      let s := ScriptBody.list items
      .ok (.block {s.nested (blockCode (blockDecls s) (items.map ScriptBody.code) true) with
        variables := blockVars s} (blockNames s)) := by
  unfold block
  exact checkBlock_legacy ..

def handler (r : Realm) (opts : Options) (name : JSString) (s : ScriptBody)
    (locals : List JSString) : Translation Piece := do
  if locals.contains name then throw .syntaxError
  if (s.variables.flatMap IR.VarDecl.names).contains name && !(r.browser || opts.legacyCatchVar) then
    throw .syntaxError
  return .handler s (some (.binding name))

def tryBlock (s : ScriptBody) (catchPart : Option (ScriptBody × Option IR.CatchParam))
    (finallyPart : Option ScriptBody) : Piece :=
  let bodies := [s] ++ (catchPart.toList.map Prod.fst) ++ finallyPart.toList
  let catcher := catchPart.map (fun (body,param) => IR.Catch.mk param body.code)
  .body ((ScriptBody.list bodies).nested (.try s.code catcher (finallyPart.map ScriptBody.code)))

/-- A loop: its code is the loop with the empty label set. -/
def loopBody (l : IR.Labelled) (variables : List IR.VarDecl) : ScriptBody :=
  {code := .labelled l, labelledRun := some l, variables}

def forTail (init : IR.ForInit) (vars : List IR.VarDecl) (parts : List Piece) :
    Translation Piece := do
  let (test,rest) := match parts with
    | .expr e :: tail => (some e.code,tail)
    | _ => (none,parts)
  let .word [59] :: rest := rest | throw (.unsupported (some .ForStatement))
  let (inc,rest) := match rest with
    | .expr e :: tail => (some e.code,tail)
    | _ => (none,rest)
  let [.word [41],.body body] := rest | throw (.unsupported (some .ForStatement))
  if let .lexical _ names _ := init then
    if names.any (body.variables.flatMap IR.VarDecl.names).contains then throw .syntaxError
  return .body (loopBody (.for init test inc body.code) (vars ++ body.variables))

def forStatement (strict : Bool) (parts : List Piece) : Translation Piece := do
  match parts with
  | _ :: _ :: .word [59] :: rest => forTail (.expression none) [] rest
  | _ :: _ :: .expr e :: .word [59] :: rest => forTail (.expression (some e.code)) [] rest
  | _ :: _ :: .word [118,97,114] :: .bindings xs :: .word [59] :: rest =>
    let vars := variables strict xs
    forTail (.variables vars.code) vars.variables rest
  | _ :: _ :: .body lexicalDecl :: rest =>
    -- An empty binding pattern creates and copies no per-iteration bindings.
    let constant := lexicalDecl.lexical.head?.any LexicalName.constant
    forTail (.lexical constant (lexicalDecl.lexical.map LexicalName.name) lexicalDecl.code) [] rest
  | _ => throw (.unsupported (some .ForStatement))

/-- Annex B runs the initializer once, before enumerating the RHS.
Even an empty enumeration can therefore leave the variable assigned. -/
def initializedForIn (n : JSString) (init rhs : Syntax.Expr) (body : ScriptBody) : ScriptBody :=
  loopBody (.initializedForIn n init.code rhs.code body.code) (.binding [n] :: blockVars body)

def forInOfStatement (strict : Bool) (parts : List Piece) : Translation Piece := do
  let asyncLoop := match parts[1]? with
    | some (.word [97,119,97,105,116]) => true
    | _ => false
  let (target,vars,rest) : IR.ForTarget × List IR.VarDecl × List Piece ← match parts.drop (if asyncLoop then 3 else 2) with
    | .expr x :: tail => do
      if x.target == .invalid then throw Gap.syntaxError
      pure (IR.ForTarget.reference x.code (x.target == .webCompat),[],tail)
    | .word [118,97,114] :: .name n :: tail =>
      pure (.binding n strict,[IR.VarDecl.binding [n]],tail)
    | .pattern (.assignment p) :: tail => pure (.pattern p,[],tail)
    | .word [118,97,114] :: .pattern (.binding p) :: tail =>
      pure (.pattern p,[.binding p.names],tail)
    | .forDecl lhs :: tail => pure (lhs,[],tail)
    | _ => throw (.unsupported (some .ForInOfStatement))
  let [.word op,.expr rhs,.word [41],.body body] := rest |
    throw (.unsupported (some .ForInOfStatement))
  if target.names.any (body.variables.flatMap IR.VarDecl.names).contains then throw .syntaxError
  let kind := if asyncLoop then IR.Iteration.asyncIterate
    else if op == [105,110] then .enumerate else .iterate
  return .body (loopBody (.forInOf target rhs.code body.code kind) (vars ++ body.variables))

abbrev Cases := List (IR.Exp × ScriptBody)

def caseBlock (before : Cases) (fallback : Option ScriptBody) (after : Cases) : IR.Cases :=
  let clauses := fun (xs : Cases) => xs.map (fun (expr,s) => IR.Clause.mk expr s.code)
  match fallback with
  | none => .clauses (clauses before)
  | some s => .withDefault (clauses before) s.code (clauses after)

def switchBlock (legacy : Bool) (before : Cases) (fallback : Option ScriptBody) (after : Cases) : Translation Piece := do
  let all := before.map Prod.snd ++ fallback.toList ++ after.map Prod.snd
  let combined := ScriptBody.list all
  if combined.usingDecl then throw .syntaxError
  checkBlock combined legacy .CaseBlock (pure (.caseBlock combined (caseBlock before fallback after)))

def switchPart (legacy : Bool) (nt : NT) (parts : List Piece) : Translation Piece := do
  match nt,parts with
  | .CaseClause,[_,.expr e,_] => return .cases [(e.code,{code := .empty})]
  | .CaseClause,[_,.expr e,_,.items xs] => return .cases [(e.code,ScriptBody.list xs)]
  | .DefaultClause,[_,_] => return .defaultClause {code := .empty}
  | .DefaultClause,[_,_,.items xs] => return .defaultClause (ScriptBody.list xs)
  | .CaseClauses,[.cases a] => return .cases a
  | .CaseClauses,[.cases a,.cases b] => return .cases (a ++ b)
  | .CaseBlock,[_,_] => switchBlock legacy [] none []
  | .CaseBlock,[_,.cases a,_] => switchBlock legacy a none []
  | .CaseBlock,[_,.defaultClause d,_] => switchBlock legacy [] (some d) []
  | .CaseBlock,[_,.cases a,.defaultClause d,_] => switchBlock legacy a (some d) []
  | .CaseBlock,[_,.defaultClause d,.cases b,_] => switchBlock legacy [] (some d) b
  | .CaseBlock,[_,.cases a,.defaultClause d,.cases b,_] => switchBlock legacy a (some d) b
  | .SwitchStatement,[_,_,.expr test,_,.caseBlock all cases] =>
    return .body {code := .switch test.code (blockDecls all) cases legacy, variables := blockVars all,
                  freeContinue := all.freeContinue}
  | _,_ => throw (.unsupported (some nt))

/-- How `production` lowers a statement-level nonterminal. As for
`NodeKind`, the lowering dispatches on this small type. -/
inductive StmtKind where
  | none | await | awaitUsingHead | awaitUsing | parameters | conciseBody | expressionBody
  | functionStatementList | single | script | scriptBody | statementList | expressionStatement
  | emptyStatement | initializer | binding | bindingList | lexicalDeclaration | usingDeclaration
  | variableStatement | forStatement | forInOf | forDeclaration | block | blockStatement
  | ifStatement | withStatement | whileStatement | doWhile | labelled | labelledItem | debugger
  | breakStatement | continueStatement | returnStatement | throwStatement | catch | finally
  | tryStatement | switch

def StmtKind.of : NT → StmtKind
  | .AwaitExpression | .CoverAwaitExpressionAndAwaitUsingDeclarationHead => .await
  | .AwaitUsingDeclarationHead => .awaitUsingHead
  | .AwaitUsingDeclaration => .awaitUsing
  | .AsyncArrowHead | .AsyncArrowBindingIdentifier | .FormalParameters | .PropertySetParameterList
  | .FormalParameterList | .FunctionRestParameter | .FormalParameter | .ArrowParameters
  | .UniqueFormalParameters | .ArrowFormalParameters => .parameters
  | .AsyncConciseBody | .ConciseBody => .conciseBody
  | .ExpressionBody => .expressionBody
  | .FunctionStatementList => .functionStatementList
  | .AsyncFunctionBody | .FunctionBody | .HoistableDeclaration | .Statement | .StatementListItem
  | .Declaration | .IterationStatement | .BreakableStatement | .LetOrConst | .CatchParameter
  | .ForBinding => .single
  | .Script => .script
  | .ScriptBody => .scriptBody
  | .StatementList => .statementList
  | .ExpressionStatement => .expressionStatement
  | .EmptyStatement => .emptyStatement
  | .Initializer => .initializer
  | .VariableDeclaration | .LexicalBinding => .binding
  | .BindingList | .VariableDeclarationList => .bindingList
  | .LexicalDeclaration => .lexicalDeclaration
  | .UsingDeclaration => .usingDeclaration
  | .VariableStatement => .variableStatement
  | .ForStatement => .forStatement
  | .ForInOfStatement => .forInOf
  | .ForDeclaration => .forDeclaration
  | .Block => .block
  | .BlockStatement => .blockStatement
  | .IfStatement => .ifStatement
  | .WithStatement => .withStatement
  | .WhileStatement => .whileStatement
  | .DoWhileStatement => .doWhile
  | .LabelledStatement => .labelled
  | .LabelledItem => .labelledItem
  | .DebuggerStatement => .debugger
  | .BreakStatement => .breakStatement
  | .ContinueStatement => .continueStatement
  | .ReturnStatement => .returnStatement
  | .ThrowStatement => .throwStatement
  | .Catch => .catch
  | .Finally => .finally
  | .TryStatement => .tryStatement
  | .CaseClause | .DefaultClause | .CaseClauses | .CaseBlock | .SwitchStatement => .switch
  | _ => .none

/-- A declaration with one binding (VariableDeclaration, LexicalBinding). -/
def bindingProduction (nt : NT) (parts : List Piece) : Translation Piece := do
  match parts with
  | [.name n] => return .bindings [([n],.identifier n none)]
  | [.name n,.expr e] => return .bindings [([n],.identifier n (some e.code))]
  | [.pattern (.binding p),.expr e] => return .bindings [(p.names,.pattern e.code p)]
  | _ => throw (.unsupported (some nt))

def forDeclaration (c : Config) (parts : List Piece) : Translation Piece := do
  match parts with
  | [.word keyword,.pattern (.binding p)] =>
    if p.names.contains (lit "let") || !decide p.names.Nodup then throw .syntaxError
    return .forDecl (.lexicalPattern p.names (keyword != [108,101,116]) none p)
  | [_,_,.name n] =>
    if n == lit "let" then throw .syntaxError
    return .forDecl (.lexical n true c.strict (some .async))
  | [.word keyword,.name n] =>
    if n == lit "let" then throw .syntaxError
    let mode := if keyword == [117,115,105,110,103] then some IR.Dispose.sync else none
    return .forDecl (.lexical n (keyword != [108,101,116]) c.strict mode)
  | _ => throw (.unsupported (some .ForDeclaration))

def catchProduction (r : Realm) (opts : Options) (parts : List Piece) : Translation Piece := do
  match parts with
  | [_,.block s _] => return .handler s none
  | [_,_,.pattern (.binding p),_,.block s locals] =>
    let bound := locals ++ s.variables.flatMap IR.VarDecl.names
    unless p.names.Nodup ∧ ¬ p.names.any bound.contains do throw .syntaxError
    return .handler s (some (.pattern p.names p))
  | [_,_,.name n,_,.block s locals] => handler r opts n s locals
  | _ => throw (.unsupported (some .Catch))

def tryProduction (parts : List Piece) : Translation Piece := do
  match parts with
  | [_,.block s _,.handler h param] => return tryBlock s (some (h,param)) none
  | [_,.block s _,.cleanup f] => return tryBlock s none (some f)
  | [_,.block s _,.handler h param,.cleanup f] => return tryBlock s (some (h,param)) (some f)
  | _ => throw (.unsupported (some .TryStatement))

/-- A statement, declaration or body production, by the kind of its
nonterminal, from the lowered parts of its children. -/
def production (r : Realm) (c : Config) (opts : Options) (nt : NT) (parts : List Piece) :
    Translation Piece := do
  let unsupported : Translation Piece := throw (.unsupported (some nt))
  match StmtKind.of nt with
  | .none => unsupported
  | .await =>
    match parts with
    | [_,.expr x] => return ofPart (result (.await x.code))
    | _ => unsupported
  | .awaitUsingHead =>
    match parts with
    | [_,.word usingWord] => return .word usingWord
    | _ => unsupported
  | .awaitUsing =>
    match parts with
    | [.word keyword,.bindings xs,_] => lexical c.strict keyword xs true
    | _ => unsupported
  | .parameters => parameterProduction c.strict nt parts
  | .conciseBody =>
    match parts with
    | [_,.body body,_] | [.body body] => return .body body
    | _ => unsupported
  | .expressionBody =>
    match parts with
    | [.expr x] => return .body {code := .return x.code}
    | _ => unsupported
  | .functionStatementList =>
    match parts with
    | [] => return .body {code := .empty}
    | [.items xs] => return .body (ScriptBody.list xs)
    | _ => unsupported
  | .single =>
    match parts with
    | [x] => return x
    | _ => unsupported
  | .script =>
    match parts with
    | [] => return .body {code := .done (.normal (some .undefined))}
    | [x] => return x
    | _ => unsupported
  | .scriptBody =>
    match parts with
    | [.items items] => return .body (ScriptBody.list items)
    | _ => unsupported
  | .statementList =>
    match parts with
    | [.body item] => return .items [item]
    | [.items items,.body item] => return .items (items ++ [item])
    | _ => unsupported
  | .expressionStatement =>
    match parts with
    | [.expr x,_] => return .body {code := .expression x.code}
    | _ => unsupported
  | .emptyStatement =>
    match parts with
    | [_] => return .body {code := .empty}
    | _ => unsupported
  | .initializer =>
    match parts with
    | [_,.expr x] => return .expr x
    | _ => unsupported
  | .binding => bindingProduction nt parts
  | .bindingList =>
    match parts with
    | [.bindings a,_,.bindings b] => return .bindings (a ++ b)
    | [x] => return x
    | _ => unsupported
  | .lexicalDeclaration =>
    match parts with
    | [.word keyword,.bindings xs,_] => lexical c.strict keyword xs
    | [x] => return x
    | _ => unsupported
  | .usingDeclaration =>
    match parts with
    | [.word keyword,.bindings xs,_] => lexical c.strict keyword xs
    | _ => unsupported
  | .variableStatement =>
    match parts with
    | [_,.bindings xs,_] => return .body (variables c.strict xs)
    | _ => unsupported
  | .forStatement => forStatement c.strict parts
  | .forInOf =>
    match parts with
    | [_,_,.word [118,97,114],.name n,.expr init,.word [105,110],.expr rhs,_,.body s] =>
      if c.strict || c.moduleGoal || !(c.annexB || r.browser) then throw .syntaxError
      return .body (initializedForIn n init rhs s)
    | _ => forInOfStatement c.strict parts
  | .forDeclaration => forDeclaration c parts
  | .block =>
    match parts with
    | [_,_] => block ((r.browser || c.annexB) && !c.strict) []
    | [_,.items xs,_] => block ((r.browser || c.annexB) && !c.strict) xs
    | _ => unsupported
  | .blockStatement =>
    match parts with
    | [.block s _] => return .body s
    | _ => unsupported
  | .ifStatement =>
    match parts with
    | [_,_,.expr x,_,.body yes] => return .body (yes.nested (.ifThen x.code yes.code))
    | [_,_,.expr x,_,.body yes,_,.body no] =>
      return .body ((ScriptBody.list [yes,no]).nested (.ifElse x.code yes.code no.code))
    | _ => unsupported
  | .withStatement =>
    match parts with
    | [_,_,.expr x,_,.body s] =>
      if c.strict then throw .syntaxError
      return .body (s.nested (.with x.code s.code))
    | _ => unsupported
  | .whileStatement =>
    match parts with
    | [_,_,.expr x,_,.body s] => return .body (loopBody (.while x.code s.code) s.variables)
    | _ => unsupported
  | .doWhile =>
    match parts with
    | [_,.body s,_,_,.expr x,_,_] => return .body (loopBody (.doWhile s.code x.code) s.variables)
    | _ => unsupported
  | .labelled =>
    match parts with
    | [.name label,_,.body body] => return .body (body.withLabel label)
    | _ => unsupported
  | .labelledItem =>
    match parts with
    | [.body body] => return .body body
    | _ => unsupported
  | .debugger =>
    match parts with
    | [_,_] => return .body {code := .debugger}
    | _ => unsupported
  | .breakStatement =>
    match parts with
    | [_,.name label,_] => return .body {code := .break (some label)}
    | [_,_] => return .body {code := .break none,freeBreak := true}
    | _ => unsupported
  | .continueStatement =>
    match parts with
    | [_,.name label,_] => return .body {code := .continue (some label)}
    | [_,_] => return .body {code := .continue none,freeContinue := true}
    | _ => unsupported
  | .returnStatement =>
    match parts with
    | [_,_] => return .body {code := .returnEmpty}
    | [_,.expr x,_] => return .body {code := .return x.code}
    | _ => unsupported
  | .throwStatement =>
    match parts with
    | [_,.expr x,_] => return .body {code := .throw x.code}
    | _ => unsupported
  | .catch => catchProduction r opts parts
  | .finally =>
    match parts with
    | [_,.block s _] => return .cleanup s
    | _ => unsupported
  | .tryStatement => tryProduction parts
  | .switch => switchPart ((r.browser || c.annexB) && !c.strict) nt parts

def containsOutsideFunction := Grammar.containsNonterminal

def checkOrdinaryFunction (params body : Node) (parsed : List Parameter)
    (program : ScriptBody) : Bool :=
  !(scriptIsStrict body && !simpleParameters parsed) &&
  !program.freeBreak && !program.freeContinue && program.namesValid &&
  !(parameterNames parsed).any (program.lexical.map LexicalName.name).contains &&
  ![params,body].any (fun t => containsOutsideFunction t .SuperCall ||
    containsOutsideFunction t .SuperProperty)

def conciseBodyContainsUseStrict (body : Node) : Bool :=
  match body.children with
  | [_,block,_] => scriptIsStrict block
  | _ => false

def functionExpression (spec : OrdinaryFunctionSyntax) (binding : Option JSString) :
    Syntax.Expr :=
  {code := .function spec binding, functionDefinition := true}

def arrowExpression (spec : OrdinaryFunctionSyntax) : Syntax.Expr :=
  {code := .arrow spec, functionDefinition := true}

def functionPiece (path : List Nat) (cfg : Config) (node params body : Node) (name : Option JSString)
    (compileParams compileBody : Config → Bool → Translation Piece) : Translation Piece := do
  let arrow := node.symbol == some .ArrowFunction || node.symbol == some .AsyncArrowFunction
  let asynchronous := body.symbol == some .AsyncFunctionBody || body.symbol == some .AsyncConciseBody
  if asynchronous && !arrow && containsOutsideFunction params .AwaitExpression then throw .syntaxError
  let directive := if arrow then conciseBodyContainsUseStrict body else scriptIsStrict body
  let inner := {cfg with strict := directive || cfg.strict}
  unless validLabelsFor inner body do throw (labelError body)
  let .params parsed ← compileParams inner false | throw (.unsupported params.symbol)
  let .body program ← compileBody inner (Tail.functionRoot inner.strict body) | throw (.unsupported body.symbol)
  if arrow then
    if directive && !simpleParameters parsed then throw .syntaxError
    if program.freeBreak || program.freeContinue || !program.namesValid ||
        (parameterNames parsed).any (program.lexical.map LexicalName.name).contains then
      throw .syntaxError
    if node.symbol == some .ArrowFunction && (containsOutsideFunction params .YieldExpression ||
        containsOutsideFunction params .AwaitExpression) then throw .syntaxError
  else unless checkOrdinaryFunction params body parsed program do throw .syntaxError
  -- InstantiateAsyncArrowFunctionExpression stores the covered head's
  -- ArrowFormalParameters, while its source text includes the async keyword.
  let formals := match params with
    | .production .AsyncArrowHead _ _ [_,xs] => xs
    | _ => params
  let spec := OrdinaryFunctionSyntax.mk (sourceText node.span) formals body inner.strict asynchronous path (.ofConfig inner)
  if arrow then return .expr (arrowExpression spec)
  if node.symbol == some .FunctionExpression || node.symbol == some .AsyncFunctionExpression then return .expr (functionExpression spec name)
  let n := name.getD (lit "*default*")
  let create := IR.FunctionDecl.ordinary spec (name.getD (lit "default"))
  let code := if node.symbol == some .FunctionDeclaration && !cfg.strict && cfg.annexB then
    IR.Stmt.legacyFunction path n else .empty
  return .body {code,variables := [.function n create]}

def hasDirectSuper (params body : Node) : Bool :=
  containsOutsideFunction params .SuperCall || containsOutsideFunction body .SuperCall

abbrev CompilePiece := List Nat → Config → Bool → Translation Piece

def methodKey (n : Piece) : Translation IR.MethodKey := do
  match n with
  | .part (.name id true) => return .privateIdentifier id
  | .part (.literal (.propertyName property)) => return .property property
  | _ => throw (.unsupported (some .ClassElementName))

def literalMethod (member : IR.Member) : Translation Piece := do
  let item ← match member with
    | .method tree (.property k) kind => do
      if hasDirectSuper tree.params tree.body then throw Gap.syntaxError
      pure (IR.Property.method tree k kind)
    | .generatorMethod tree (.property k) => pure (IR.Property.generatorMethod tree k)
    | .method _ (.privateIdentifier _) _ | .generatorMethod _ (.privateIdentifier _) =>
      throw Gap.syntaxError
    | _ => throw (.unsupported (some .PropertyDefinition))
  return .part (.literal (.definition item))

def generatorPiece (path : List Nat) (cfg : Config) (node : Node)
    (children : List CompilePiece) : Translation Piece := do
  let .ok g := GeneratorDefinition.ofNode node | throw (.unsupported node.symbol)
  match validGenerator cfg.strict node with
  | .error .syntaxError | .ok false => throw .syntaxError
  | .error .stringLimit => throw .stringLimit
  | .error (.invalidTree nt) => throw (.unsupported nt)
  | .ok true => pure PUnit.unit
  let inner := {cfg with strict := scriptIsStrict g.body || cfg.strict}
  unless validLabelsFor inner g.body do throw (labelError g.body)
  let operands := (node.children.zip children).filter (·.1.symbol.isSome) |>.map Prod.snd
  let b :: ps :: rest := operands.reverse | throw (.unsupported node.symbol)
  let .params _ ← ps (0::path) inner false | throw (.unsupported g.params.symbol)
  let .body program ← b (1::path) inner false | throw (.unsupported g.body.symbol)
  if program.freeBreak || program.freeContinue || !program.namesValid then throw .syntaxError
  let tree := OrdinaryFunctionSyntax.mk (sourceText node.span) g.params g.body inner.strict g.asynchronous path (.ofConfig inner)
  if g.isMethod then
    let [key] := rest | throw (.unsupported node.symbol)
    return .member (.generatorMethod tree (← methodKey (← key (2::path) cfg false)))
  let binding := g.binding.bind identifierStringValue
  if let some name := g.binding then
    unless validIdentifier inner.strict cfg.moduleGoal name do throw .syntaxError
    if binding.isNone then throw .stringLimit
  if let .declaration _ := g.form then
    let create := IR.FunctionDecl.generator tree binding
    return .body {code := .empty,variables := [.function (binding.getD syntheticDefault) create]}
  return .expr {code := .generator tree binding, functionDefinition := true}

def classPiece (r : Realm) (cfg : Config) (node : Node) (path : List Nat) (nt : NT)
    (xs : List Piece) : Translation Piece := do
  let invalid := Gap.unsupported (some nt)
  match nt,xs with
  | .ClassDeclaration,_ | .ClassExpression,_ =>
    let (name,tail) ← match xs with
      | [_,.name n,.classTail h es] => pure (some n,(h,es))
      | [_,.classTail h es] => pure (none,(h,es))
      | _ => throw invalid
    if nt == .ClassExpression then
      return .expr (classExpression (sourceText node.span) tail.1 tail.2 (.ofConfig cfg) name)
    return .body {code := .classDeclaration (sourceText node.span) tail.1 tail.2 (.ofConfig cfg) name,
                  lexical := [⟨name.getD syntheticDefault,false⟩]}
  | .ClassTail,[_,_] => return .classTail none []
  | .ClassTail,[.expr base,_,_] => return .classTail (some base.code) []
  | .ClassTail,[_,.elements es,_] => return .classTail none es
  | .ClassTail,[.expr base,_,.elements es,_] => return .classTail (some base.code) es
  | .ClassHeritage,[_,.expr base] => return .expr base
  | .ClassBody,[.elements es] | .ClassElementList,[.elements es] => return .elements es
  | .ClassElementList,[.elements es,.elements more] => return .elements (es ++ more)
  | .ClassElement,[.member m] | .ClassElement,[_,.member m]
  | .ClassElement,[.member m,_] | .ClassElement,[_,.member m,_] => return .elements [⟨node,m⟩]
  | .ClassElement,[.word [59]] => return .elements [⟨node,.empty⟩]
  | .FieldDefinition,[key] => return .member (.field (← methodKey key) none path)
  | .FieldDefinition,[key,.expr _] =>
    let some init := node.children[1]? | throw invalid
    return .member (.field (← methodKey key) (some init) path)
  | .ClassStaticBlock,[_,_,.body _,_] =>
    let some body := node.children[2]? | throw invalid
    return .member (.block body path)
  | .ClassStaticBlockBody,[.body body] => return .body body
  | .ClassStaticBlockStatementList,[] => return .body {code := .done (.normal (some .undefined))}
  | .ClassStaticBlockStatementList,[.items items] => return .body (ScriptBody.list items)
  | _,_ => throw invalid

def methodPiece (path : List Nat) (cfg : Config) (node params body : Node)
    (kind : MethodKind) (keyPart compileParams compileBody : CompilePiece) : Translation Piece := do
  let name ← keyPart (2::path) cfg false
  let property ← methodKey name
  let directive := scriptIsStrict body
  let inner := {cfg with strict := directive || cfg.strict}
  unless validLabelsFor inner body do throw (labelError body)
  let .params parsed ← compileParams (0::path) inner false | throw (.unsupported params.symbol)
  let .body program ← compileBody (1::path) inner (Tail.functionRoot inner.strict body) |
    throw (.unsupported body.symbol)
  let asynchronous := kind == .asynchronous
  if (directive && !simpleParameters parsed) ||
      (asynchronous && containsOutsideFunction params .AwaitExpression) ||
      (parameterNames parsed).any (program.lexical.map LexicalName.name).contains ||
      program.freeBreak || program.freeContinue || !program.namesValid then throw .syntaxError
  let tree := OrdinaryFunctionSyntax.mk (sourceText node.span) params body inner.strict asynchronous path (.ofConfig inner)
  return .member (.method tree property kind)

def checkBlockNode (node : Node) (legacy : Bool) : Translation Piece → Translation Piece :=
  fun result => match Grammar.LegacyFunctions.validBlock node legacy with
    | .ok true => result
    | .ok false | .error .syntaxError => .error .syntaxError
    | .error .stringLimit => .error .stringLimit
    | .error (.invalidTree nt) => .error (.unsupported nt)

def ifArm (cfg : Config) (child : Option Node) (part : Piece) : Translation Piece := do
  unless child.any (·.symbol == some .FunctionDeclaration) do return part
  if cfg.strict || !cfg.annexB || cfg.moduleGoal then throw .syntaxError
  let .body fn := part | throw (.unsupported (some .FunctionDeclaration))
  let .block stmt _ ← block true [fn] | throw (.unsupported (some .Block))
  return .body stmt

def withLegacySites (cfg : Config) (opts : Options) (tree : Node) (path : List Nat)
    (body : ScriptBody) : Translation ScriptBody :=
  if !tree.containsRec .FunctionDeclaration || cfg.strict then .ok body
  else match Runtime.LegacyFunctions.forCode tree cfg.annexB path (cfg.annexB || opts.legacyCatchVar) with
    | .error err => .error err
    | .ok sites => .ok {body with legacySites := sites}

/-- The role of a nonterminal in one lowering step. `compileNode` dispatches
on this small type: `NodeKind.of nt` is a closed term for each node, which the
kernel evaluates once per nonterminal, while a match on `NT` itself
instantiates a case split over all its constructors at every node. -/
inductive NodeKind where
  | staticBlockBody | generator | classDecl | labelledItem | methodDefinition | asyncMethod
  | classElementName | asyncFunction | plainFunction | asyncArrow | arrow | arrowParameters
  | identifierReference | bindingName | regExpLiteral | templateToken
  | classTail | ifStatement | block | classPart | propertyDefinition | generatorBody | yield
  | returnStatement | templateLiteral | substitutions | memberOrCall | destructuring | assignment
  | literalObject | expression | statement

def NodeKind.of : NT → NodeKind
  | .ClassStaticBlockBody => .staticBlockBody
  | .GeneratorDeclaration | .GeneratorExpression | .GeneratorMethod | .AsyncGeneratorDeclaration
  | .AsyncGeneratorExpression | .AsyncGeneratorMethod => .generator
  | .ClassExpression | .ClassDeclaration => .classDecl
  | .LabelledItem => .labelledItem
  | .MethodDefinition => .methodDefinition
  | .AsyncMethod => .asyncMethod
  | .ClassElementName => .classElementName
  | .AsyncFunctionDeclaration | .AsyncFunctionExpression => .asyncFunction
  | .FunctionDeclaration | .FunctionExpression => .plainFunction
  | .AsyncArrowFunction => .asyncArrow
  | .ArrowFunction => .arrow
  | .ArrowParameters => .arrowParameters
  | .IdentifierReference => .identifierReference
  | .LabelIdentifier | .BindingIdentifier => .bindingName
  | .RegularExpressionLiteral => .regExpLiteral
  | .NoSubstitutionTemplate | .TemplateHead | .TemplateMiddle | .TemplateTail => .templateToken
  | .ClassTail => .classTail
  | .IfStatement => .ifStatement
  | .Block | .CaseBlock => .block
  | .ClassHeritage | .ClassBody | .ClassElementList | .ClassElement | .FieldDefinition
  | .ClassStaticBlock | .ClassStaticBlockStatementList => .classPart
  | .PropertyDefinition => .propertyDefinition
  | .GeneratorBody | .AsyncGeneratorBody => .generatorBody
  | .YieldExpression => .yield
  | .ReturnStatement => .returnStatement
  | .TemplateLiteral => .templateLiteral
  | .SubstitutionTemplate | .TemplateSpans | .TemplateMiddleList => .substitutions
  | .MemberExpression | .CallExpression => .memberOrCall
  | .BindingPattern | .ObjectBindingPattern | .ArrayBindingPattern | .BindingRestProperty
  | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
  | .BindingElement | .SingleNameBinding | .BindingRestElement
  | .AssignmentPattern | .ObjectAssignmentPattern | .ArrayAssignmentPattern | .AssignmentRestProperty
  | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement | .AssignmentProperty
  | .AssignmentElement | .AssignmentRestElement | .DestructuringAssignmentTarget => .destructuring
  | .AssignmentExpression => .assignment
  | .ArrayLiteral | .ElementList | .Elision | .SpreadElement
  | .ObjectLiteral | .PropertyDefinitionList
  | .PropertyName | .LiteralPropertyName | .ComputedPropertyName | .CoverInitializedName => .literalObject
  | .Literal | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList
  | .ParenthesizedExpression | .SuperProperty | .MetaProperty
  | .ImportMeta | .ImportCall | .NewTarget | .NewExpression | .SuperCall | .Arguments
  | .ArgumentList | .OptionalExpression | .OptionalChain | .LeftHandSideExpression
  | .CallMemberExpression | .CoverCallExpressionAndAsyncArrowHead | .UpdateExpression
  | .UnaryExpression | .ExponentiationExpression | .MultiplicativeExpression
  | .MultiplicativeOperator | .AdditiveExpression | .ShiftExpression | .RelationalExpression
  | .EqualityExpression | .BitwiseANDExpression | .BitwiseORExpression | .BitwiseXORExpression
  | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression | .CoalesceExpressionHead
  | .ShortCircuitExpression | .ConditionalExpression
  | .AssignmentOperator | .Expression => .expression
  | _ => .statement

/-- The rest of a production's lowering, once its children are lowered,
in the order of the tests that apply to its kind. -/
def assemble (r : Realm) (opts : Options) (cfg : Config) (node : Node) (env : Env)
    (path : List Nat) (nt : NT) (kind : NodeKind) (tail : Bool) (xs : List Piece) :
    Translation Piece :=
  match kind with
  | .block => checkBlockNode node ((r.browser || cfg.annexB) && !cfg.strict) (production r cfg opts nt xs)
  | .classTail | .classDecl | .classPart | .staticBlockBody => classPiece r cfg node path nt xs
  | .propertyDefinition =>
    match xs with
    | [.member m] => literalMethod m
    | _ => do return ofPart (← LiteralObjects.production cfg nt (← xs.mapM toPart))
  | .generatorBody =>
    match xs with
    | [.body body] => return .body body
    | _ => throw (.unsupported node.symbol)
  | .yield =>
    match xs with
    | [_] => return ofPart (result .yieldEmpty)
    | [_,.expr x] => return ofPart (result (.yield x.code false))
    | [_,_,.expr x] => return ofPart (result (.yield x.code true))
    | _ => throw (.unsupported node.symbol)
  | .returnStatement =>
    if env .Yield && env .Await then
      match xs with
      | [_,.expr x,_] => return .body {code := .returnAwait x.code}
      | _ => production r cfg opts nt xs
    else production r cfg opts nt xs
  | .templateLiteral => do
    let [.substitutions subs] := xs | throw (.unsupported (some nt))
    unless validTemplate node do throw .syntaxError
    if env .Tagged then return .template path node subs
    return .expr {code := .template node subs}
  | .substitutions => do
    return .substitutions (← xs.mapM fun item => match item with
      | .substitutions es => pure es
      | .expr x => pure [x.code]
      | _ => throw (.unsupported (some nt))).flatten
  | .memberOrCall =>
    match xs with
    | [.expr tag,.template location literal subs] =>
      return .expr {code := .taggedTemplate tag.code location literal subs tail}
    | _ => expressionPiece r opts cfg nt tail xs
  | .destructuring => do return .pattern (← Destructuring.production cfg nt (← xs.mapM asPattern))
  | .assignment =>
    match xs with
    | [.pattern (.assignment p),.word [61],.expr rhs] => return .expr {code := .destructure p rhs.code}
    | _ => expressionPiece r opts cfg nt tail xs
  | .literalObject => do return ofPart (← LiteralObjects.production cfg nt (← xs.mapM toPart))
  | .expression => expressionPiece r opts cfg nt tail xs
  | _ => production r cfg opts nt xs
where
  /-- An expression production. A general production with a single
  expression part is that expression (`Syntax.production1`). -/
  expressionPiece (r : Realm) (opts : Options) (cfg : Config) (nt : NT) (tail : Bool)
      (xs : List Piece) : Translation Piece :=
    match Syntax.ExprKind.of nt,xs with
    | .general,[.expr x] => return .expr x
    | _,_ => do return ofPart (← Syntax.production r cfg opts.legacyCallTargets nt (← xs.mapM toPart) tail)

/-- A production lowered from its lowered children: each child is lowered
with the path, grammatical context and tail position selected here. -/
def genericPiece (r : Realm) (opts : Options) (node : Node) (env : Env) (nt : NT) (kind : NodeKind)
    (children : List CompilePiece) : CompilePiece := fun path cfg tail => do
  let xs ← children.zipIdx.mapM fun (f,i) => do
    let part ← f (i::path) cfg (Tail.child nt node.children i && tail)
    if nt == .IfStatement then ifArm cfg node.children[i]? part else pure part
  assemble r opts cfg node env path nt kind tail xs

def tokenPiece (r : Realm) (cfg : Config) (node : Node) (nt : NT) (children : List CompilePiece)
    (path : List Nat) : Translation Piece := do
  match NodeKind.of nt with
  | .staticBlockBody =>
    unless validLabelsFor {cfg with strict := true} node do throw (labelError node)
    return ofPart (← token r cfg nt node)
  | .generator => generatorPiece path cfg node children
  | .regExpLiteral => return ofPart (result (.regExp node))
  | .templateToken => return .substitutions []
  | _ => return ofPart (← token r cfg nt node)

def namedFunction (path : List Nat) (cfg : Config) (node binding params body : Node)
    (ps b : CompilePiece) : Translation Piece := do
  unless validIdentifier (scriptIsStrict body || cfg.strict) cfg.moduleGoal binding do
    throw .syntaxError
  let some name := identifierStringValue binding | throw .stringLimit
  functionPiece path cfg node params body (some name) (ps (0::path)) (b (1::path))

def labelledItemPiece (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg tail =>
  match ns,children with
  | [.production cnt ..],[statement] =>
    -- LexicallyScopedDeclarations of LabelledItem : Statement is empty,
    -- but TopLevelVarScopedDeclarations recurses through a chain of labels.
    if cnt == .Statement then do
      let .body item ← statement (0::path) cfg tail | throw (.unsupported node.symbol)
      return .body {item with blockScope := some []}
    else generic cfg
  | _,_ => generic cfg

def methodDefinitionPiece (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg _ =>
  match ns,children with
  | [.terminal _,_,_,_,_,body,_],[_,k,_,_,_,b,_] =>
    methodPiece path cfg node emptyMethodParams body .getter k (fun _ _ _ => .ok (.params [])) b
  | [_,_,params,_,_,body,_],[k,_,ps,_,_,b,_] => methodPiece path cfg node params body .ordinary k ps b
  | [_,_,_,params,_,_,body,_],[_,k,_,ps,_,_,b,_] => methodPiece path cfg node params body .setter k ps b
  | _,[f] => f path cfg false
  | _,_ => generic cfg

def asyncMethodPiece (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg _ =>
  match ns,children with
  | [_,_,_,params,_,_,body,_],[_,k,_,ps,_,_,b,_] =>
    methodPiece path cfg node params body .asynchronous k ps b
  | _,_ => generic cfg

def asyncFunctionPiece (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg _ =>
  match ns,children with
  | [_,_,binding,_,params,_,_,body,_],[_,_,_,_,ps,_,_,b,_] =>
    namedFunction path cfg node binding params body ps b
  | [_,_,_,params,_,_,body,_],[_,_,_,ps,_,_,b,_] =>
    functionPiece path cfg node params body none (ps (0::path)) (b (1::path))
  | _,_ => generic cfg

def plainFunctionPiece (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg _ =>
  match ns,children with
  | [_,binding,_,params,_,_,body,_],[_,_,_,ps,_,_,b,_] =>
    namedFunction path cfg node binding params body ps b
  | [_,_,params,_,_,body,_],[_,_,ps,_,_,b,_] =>
    functionPiece path cfg node params body none (ps (0::path)) (b (1::path))
  | _,_ => generic cfg

def arrowPiece (async : Bool) (node : Node) (ns : List Node) (children : List CompilePiece)
    (generic : Config → Translation Piece) : CompilePiece := fun path cfg _ =>
  match async,ns,children with
  | true,[_,params,_,body],[_,ps,_,b] | true,[params,_,body],[ps,_,b] | false,[params,_,body],[ps,_,b] =>
    functionPiece path cfg node params body none (ps (0::path)) (b (1::path))
  | _,_,_ => generic cfg

def bindingNamePiece (cfg : Config) (node : Node) : Translation Piece := do
  unless validIdentifier cfg.strict cfg.moduleGoal node do throw .syntaxError
  let some name := identifierStringValue node | throw .stringLimit
  return .name name

/-- A production node, by the kind of its nonterminal. Productions without
a dedicated lowering, and dedicated ones whose children do not have the
expected shape, are lowered by `genericPiece`. -/
def productionPiece (r : Realm) (opts : Options) (node : Node) (nt : NT) (env : Env) (ns : List Node)
    (children : List CompilePiece) : CompilePiece := fun path cfg tail =>
  let kind := NodeKind.of nt
  let generic := fun (cfg : Config) => genericPiece r opts node env nt kind children path cfg tail
  match kind with
  | .staticBlockBody => do
    unless validLabelsFor {cfg with strict := true} node do throw (labelError node)
    generic cfg
  | .generator => generatorPiece path cfg node children
  | .classDecl => generic {cfg with strict := true}
  | .classTail => do
    if !validClassTail node then throw .syntaxError
    generic cfg
  | .labelledItem => labelledItemPiece node ns children generic path cfg tail
  | .methodDefinition => methodDefinitionPiece node ns children generic path cfg tail
  | .asyncMethod => asyncMethodPiece node ns children generic path cfg tail
  | .classElementName =>
    match children with
    | [f] => f path cfg false
    | _ => generic cfg
  | .asyncFunction => asyncFunctionPiece node ns children generic path cfg tail
  | .plainFunction => plainFunctionPiece node ns children generic path cfg tail
  | .asyncArrow => arrowPiece true node ns children generic path cfg tail
  | .arrow => arrowPiece false node ns children generic path cfg tail
  | .arrowParameters =>
    match ns with
    | [.production cnt ..] =>
      if cnt == .CoverParenthesizedExpressionAndArrowParameterList then
        throw (.unsupported (some .ArrowFormalParameters))
      else generic cfg
    | _ => generic cfg
  | .identifierReference => do return ofPart (← identifier cfg node)
  | .bindingName => bindingNamePiece cfg node
  | _ => generic cfg

/-- One bottom-up translation step. Each child is compiled with the
path, grammatical context and tail position selected by its parent.
The local early errors are checked only for the nonterminals they
concern (`exprGuard`, `stmtGuard`). -/
def compileNode (r : Realm) (opts : Options) (node : Node) (children : List CompilePiece) :
    CompilePiece := fun path cfg tail => do
    if exprGuard node then
      unless validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets) node do
        throw .syntaxError
    if stmtGuard node then
      match validStatementNode {cfg with annexB := cfg.annexB || r.browser}
          (r.browser || opts.legacyCallTargets) (r.browser || opts.legacyCatchVar) node with
      | .error .syntaxError => throw .syntaxError
      | .error .stringLimit => throw .stringLimit
      | .error (.invalidTree nt) => throw (.unsupported nt)
      | .ok () => pure PUnit.unit
    match node with
    | .terminal _ => return .word node.text
    | .token nt .. => tokenPiece r cfg node nt children path
    | .production nt _ env ns => productionPiece r opts node nt env ns children path cfg tail

def translateBody (r : Realm) (c : Config) (opts : Options) (tree : Node)
    (basePath : List Nat := []) : Translation Piece :=
  if !runtimeCoversReady tree then .error (.unsupported (Syntax.pendingCover tree)) else
  (tree.fold (compileNode r opts)) basePath c (Tail.functionRoot c.strict tree)

def translatedScript (r : Realm) (opts : Options) (c : Config) (tree : Node) :
    Translation ScriptBody := do
  let config := {c with strict := scriptIsStrict tree, annexB := c.annexB || r.browser}
  unless validLabelsFor config tree do throw (labelError tree)
  let .body body ← translateBody r config opts tree | throw (.unsupported (some .Script))
  if body.freeBreak || body.freeContinue || body.usingDecl || !body.namesValid then throw .syntaxError
  if containsOutsideFunction tree .NewTarget || containsOutsideFunction tree .SuperCall ||
      containsOutsideFunction tree .SuperProperty || !allPrivateIdentifiersValid tree [] then
    throw .syntaxError
  withLegacySites config opts tree [] body

def scriptBody (r : Realm) (opts : Options) (d : Parse c .Script [] tokens) :
    Translation ScriptBody := translatedScript r opts c (root d)

/-- Literal early errors apply even to unexecuted branches and nested
functions. Check before creating a script execution context. -/
def checkedEvaluation (r : Realm) (c : Config) (id : Nat) (tree : Node) (body : BodyCode) :
    Statement :=
  if tree.contains .RegularExpressionLiteral then completed r do
    validateLiterals c.annexB tree
    scriptEvaluation r id body
  else scriptEvaluation r id body

def evaluateRefined (r : Realm) (opts : Options) (id : Nat) (d : Parse c .Script [] tokens)
    (tree : Node) (_ : Refines c (root d) tree) : Translation Statement := do
  return checkedEvaluation r c id tree ((← translatedScript r opts c tree).denote r)

def evaluate (r : Realm) (opts : Options) (id : Nat) (d : Parse c .Script [] tokens) :
    Translation Statement := do
  return checkedEvaluation r c id (root d) ((← scriptBody r opts d).denote r)

end ScriptSyntax
theorem ScriptSyntax.fold_terminal {r : Realm} {opts : ScriptSyntax.Options} (w : Grammar.Stream) :
    (Node.terminal w).fold (ScriptSyntax.compileNode r opts) =
      fun _ _ _ => .ok (.word (spelling w)) := rfl

end Ecma262.Runtime

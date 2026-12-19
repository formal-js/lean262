module

public import Ecma262.Runtime.ScriptEvaluation
public import Ecma262.Runtime.ClassDefinition
public import Ecma262.Runtime.Async
public import Ecma262.Runtime.ForIn
public import Ecma262.Runtime.Parameters

@[expose] public section

namespace Ecma262.Runtime
namespace IR

/-!
# Statement IR

The lowering of statements, declarations and bodies produces this data. As
for expressions, each constructor of `Stmt` corresponds to one combinator of
the statement semantics, and `Stmt.denote` maps it to exactly the closure that
the combinator builds, with the realm as its argument. The evaluation of a
lowered statement is the denotation of its data by definition.

Expressions inside statements are `Code`, binding and assignment patterns
are `Pattern` and class elements are `ClassElement`.
-/

/-- Expression code of Script and function bodies. -/
abbrev Exp := Code

/-- A hoistable function declaration. Instantiation reads the realm from the
running execution context, so its denotation needs no realm. -/
inductive FunctionDecl where
  /-- InstantiateOrdinaryFunctionObject (and its async form) with the name
  that SetFunctionName receives. -/
  | ordinary (tree : OrdinaryFunctionSyntax) (name : JSString)
  /-- InstantiateGeneratorDeclaration (and its async form). -/
  | generator (tree : OrdinaryFunctionSyntax) (binding : Option JSString)

def FunctionDecl.instantiate : FunctionDecl → EnvId → Option PrivateEnv → Program ObjectId
  | .ordinary tree name => instantiateOrdinaryFunctionDeclaration tree (.inl (.str name))
  | .generator tree binding => instantiateGeneratorDeclaration tree binding

/-- VarScopedDeclarations. -/
inductive VarDecl where
  | binding (names : List JSString)
  | function (name : JSString) (decl : FunctionDecl)

def VarDecl.names : VarDecl → List JSString
  | .binding ns => ns
  | .function n _ => [n]

def VarDecl.denote : VarDecl → VarScoped
  | .binding ns => .binding ns
  | .function n d => .function n d.instantiate

/-- LexicallyScopedDeclarations of a block. -/
inductive BlockDecl where
  | lexical (names : List JSString) (constant : Bool)
  | function (name : JSString) (decl : FunctionDecl)

def BlockDecl.denote : BlockDecl → BlockDeclaration
  | .lexical names constant => .lexical names constant
  | .function name d => .function name d.instantiate

/-- The DisposeCapability hint of a `using` or `await using` declaration. -/
inductive Dispose where
  | sync
  | async

def Dispose.denote (r : Realm) : Dispose → DisposeKind
  | .sync => .sync
  | .async => .asyncDispose (wrapDisposeMethod r)

def Dispose.denoteOpt (r : Realm) : Option Dispose → Option DisposeKind
  | none => none
  | some d => some (d.denote r)

/-- A LexicalBinding or VariableDeclaration. -/
inductive Binding where
  | identifier (name : JSString) (init : Option Exp)
  | pattern (init : Exp) (bindPattern : Pattern)

def Binding.denote (r : Realm) : Binding → BindingItem
  | .identifier name none => .identifier name none
  | .identifier name (some x) => .identifier name (some (x.rhs r))
  | .pattern init p => .pattern (init.denote r) (p.denote r)

def Binding.denoteAll (r : Realm) : List Binding → List BindingItem
  | [] => []
  | b :: bs => b.denote r :: Binding.denoteAll r bs

/-- The CatchParameter of a Catch clause. -/
inductive CatchParam where
  | binding (name : JSString)
  | pattern (names : List JSString) (bindPattern : Pattern)

/-- BoundNames of a CatchParameter. -/
def CatchParam.names : CatchParam → List JSString
  | .binding name => [name]
  | .pattern names _ => names

def CatchParam.denote (r : Realm) : CatchParam → CatchParameter
  | .binding name => ⟨[name],fun v eid => do initializeBinding (← required eid) name v⟩
  | .pattern names p => ⟨names,p.denote r⟩

@[simp] theorem CatchParam.denote_boundNames (r : Realm) (c : CatchParam) :
    (c.denote r).boundNames = c.names := by
  cases c <;> rfl

def CatchParam.denoteOpt (r : Realm) : Option CatchParam → Option CatchParameter
  | none => none
  | some p => some (p.denote r)

/-- The ForDeclaration, ForBinding or LeftHandSideExpression of a for-in,
for-of or for-await-of statement. -/
inductive ForTarget where
  | reference (target : Exp) (webCompat : Bool)
  /-- A `var` binding, resolved as an IdentifierReference. -/
  | binding (name : JSString) (strict : Bool)
  /-- An AssignmentPattern, or the BindingPattern of a `var` ForBinding;
  either is initialized with an undefined environment. -/
  | pattern (bindPattern : Pattern)
  | lexical (name : JSString) (constant strict : Bool) (dispose : Option Dispose)
  | lexicalPattern (names : List JSString) (constant : Bool) (dispose : Option Dispose)
      (bindPattern : Pattern)

def ForTarget.names : ForTarget → List JSString
  | .lexical name .. => [name]
  | .lexicalPattern ns .. => ns
  | _ => []

def ForTarget.denote (r : Realm) : ForTarget → Runtime.ForTarget
  | .reference x webCompat => .reference (x.denote r) webCompat
  | .binding name strict => forBinding name strict
  | .pattern p => .pattern (fun v => p.denote r v none)
  | .lexical name constant strict dispose => .lexical name constant strict (Dispose.denoteOpt r dispose)
  | .lexicalPattern names constant dispose p =>
    .lexicalPattern names constant (Dispose.denoteOpt r dispose) (p.denote r)

inductive Iteration where
  | enumerate
  | iterate
  | asyncIterate

def Iteration.denote (r : Realm) : Iteration → IterationKind
  | .enumerate => .enumerate
  | .iterate => .iterate
  | .asyncIterate => .asyncIterate (asyncIterationOps r)

end IR

/-- EvaluateBody for Initializer skips FunctionDeclarationInstantiation.
The same name record is passed through even for a Symbol or a Private Name. -/
def evaluateClassFieldInitializer (r : Realm) (name : Key ⊕ PrivateName)
    (rhs : Syntax.Expr) : Program Value :=
  match rhs.named r with
  | some namedEvaluation => namedEvaluation name
  | none => evalValue r (rhs.eval r)

/-- A lowered ClassExpression. -/
def classExpression (source : Grammar.Source) (heritage : Option IR.Code)
    (elements : List IR.ClassElement) (sourceFlags : SourceFlags) (binding : Option JSString) :
    Syntax.Expr :=
  {code := .class source heritage elements sourceFlags binding, functionDefinition := true}

/-- The ClassSyntax that a lowered class evaluates. -/
def IR.classSyntax (r : Realm) (source : Grammar.Source) (heritage : Option IR.Code)
    (elements : List IR.ClassElement) (sourceFlags : SourceFlags) : ClassSyntax :=
  ⟨source,heritage.map (·.denote r),elements.map (·.denote r),sourceFlags⟩

theorem classExpression_eval (r : Realm) (source : Grammar.Source) (heritage : Option IR.Code)
    (elements : List IR.ClassElement) (sourceFlags : SourceFlags) (binding : Option JSString) :
    (classExpression source heritage elements sourceFlags binding).eval r =
      do return .value (← classExpressionEvaluation
        (IR.classSyntax r source heritage elements sourceFlags) binding) := by
  cases heritage <;>
    simp [classExpression,IR.Expr.eval,IR.Code.denote,IR.classSyntax,IR.Code.denoteOpt,
      IR.ClassElement.denoteAll_eq]

theorem classExpression_named (r : Realm) (source : Grammar.Source) (heritage : Option IR.Code)
    (elements : List IR.ClassElement) (sourceFlags : SourceFlags) (binding : Option JSString) :
    (classExpression source heritage elements sourceFlags binding).named r =
      if binding.isSome then none else some (fun name => classExpressionEvaluation
        (IR.classSyntax r source heritage elements sourceFlags) none (some name)) := by
  cases heritage <;>
    simp [classExpression,IR.Expr.named,IR.Code.named,IR.classSyntax,IR.Code.denoteOpt,
      IR.ClassElement.denoteAll_eq]

/-- `export default` AssignmentExpression `;`: NamedEvaluation with
"default", then initialization of the synthetic binding *default*. -/
def ModuleBody.defaultExpression (r : Realm) (x : Syntax.Expr) : Statement := do
  let v ← (x.rhs r).evaluate r (some Grammar.moduleDefault)
  initializeBoundName r true Grammar.syntheticDefault v (← currentContext).lexical
  return .normal none

namespace IR

mutual
/-- A statement evaluation. Each constructor is one combinator. -/
inductive Stmt where
  | empty
  /-- A body that completes with the given completion, such as the empty
  Script. -/
  | done (c : Completion)
  | expression (x : Exp)
  /-- A StatementList. -/
  | sequence (items : List Stmt)
  | lexical (strict : Bool) (dispose : Option Dispose) (items : List Binding)
  | variables (strict : Bool) (items : List Binding)
  | block (decls : List BlockDecl) (items : List Stmt) (legacyFunctions : Bool)
  | ifThen (test : Exp) (yes : Stmt)
  | ifElse (test : Exp) (yes no : Stmt)
  | with (object : Exp) (body : Stmt)
  /-- A labelled statement or a loop, with the empty label set. -/
  | labelled (item : Labelled)
  | switch (test : Exp) (decls : List BlockDecl) (cases : Cases) (legacyFunctions : Bool)
  | debugger
  | «break» (label : Option JSString)
  | «continue» (label : Option JSString)
  | returnEmpty
  | «return» (x : Exp)
  /-- A return in an async generator body, which awaits the value. -/
  | returnAwait (x : Exp)
  | throw (x : Exp)
  | try (body : Stmt) (handler : Option Catch) (cleanup : Option Stmt)
  /-- The Annex B.3.2 evaluation of a FunctionDeclaration in a block. -/
  | legacyFunction (path : List Nat) (name : JSString)
  /-- A ClassDeclaration, with the parts of its ClassSyntax. -/
  | classDeclaration (source : Grammar.Source) (heritage : Option Exp)
      (elements : List ClassElement) (sourceFlags : SourceFlags) (binding : Option JSString)
  /-- The body of a class field initializer. -/
  | fieldInitializer (name : Key ⊕ PrivateName) (rhs : Expr)
  /-- `export default` AssignmentExpression `;`. -/
  | exportDefault (x : Expr)

/-- A statement that receives the label set of its enclosing labelled
statements. -/
inductive Labelled where
  /-- A statement that ignores the label set. -/
  | plain (s : Stmt)
  | label (name : JSString) (item : Labelled)
  | «while» (test : Exp) (body : Stmt)
  | doWhile (body : Stmt) (test : Exp)
  | «for» (init : ForInit) (test increment : Option Exp) (body : Stmt)
  | forInOf (target : ForTarget) (source : Exp) (body : Stmt) (kind : Iteration)
  /-- Annex B.3.5: `for (var name = init in source)`. -/
  | initializedForIn (name : JSString) (init source : Exp) (body : Stmt)

/-- A Catch clause. -/
structure Catch where
  param : Option CatchParam
  body : Stmt

inductive ForInit where
  | expression (x : Option Exp)
  | variables (decls : Stmt)
  | lexical (constant : Bool) (names : List JSString) (decls : Stmt)

structure Clause where
  selector : Exp
  body : Stmt

/-- A CaseBlock, with the clauses before and after the default clause. -/
inductive Cases where
  | clauses (before : List Clause)
  | withDefault (before : List Clause) (fallback : Stmt) (after : List Clause)
end

mutual
def Stmt.denote (r : Realm) : Stmt → Statement
  | .empty => emptyStatement
  | .done c => .done c
  | .expression x => expressionStatement r (x.denote r)
  | .sequence items => Runtime.sequence (Stmt.denoteAll r items)
  | .lexical strict dispose items =>
    lexicalDeclaration r strict (Dispose.denoteOpt r dispose) (Binding.denoteAll r items)
  | .variables strict items => variableStatement r strict (Binding.denoteAll r items)
  | .block decls items legacy =>
    blockStatement r (decls.map BlockDecl.denote) (Stmt.denoteAll r items) legacy (some (await r))
  | .ifThen test yes => ifStatement r (test.denote r) (yes.denote r)
  | .ifElse test yes no => ifStatement r (test.denote r) (yes.denote r) (no.denote r)
  | .with x body => withStatement r (x.denote r) (body.denote r)
  | .labelled item => item.denote r []
  | .switch test decls cases legacy =>
    breakable (fun _ => switchStatement r (test.denote r) (decls.map BlockDecl.denote)
      (cases.denote r) legacy) []
  | .debugger => Program.issue .debugAction
  | .break label => breakStatement label
  | .continue label => continueStatement label
  | .returnEmpty => returnStatement r none
  | .return x => returnStatement r (some (x.denote r))
  | .returnAwait x => returnStatement r (some (x.denote r)) (some (await r))
  | .throw x => throwStatement r (x.denote r)
  | .try body handler cleanup =>
    tryStatement r (body.denote r) (Catch.denoteOpt r handler) (Stmt.denoteOpt r cleanup)
  | .legacyFunction path name => Runtime.LegacyFunctions.evaluate path name
  | .classDeclaration source heritage elements flags binding =>
    classDeclarationEvaluation r ⟨source,heritage.map (·.denote r),elements.map (·.denote r),flags⟩
      binding
  | .fieldInitializer name rhs => do return .returnValue (← evaluateClassFieldInitializer r name rhs)
  | .exportDefault x => ModuleBody.defaultExpression r x

def Stmt.denoteAll (r : Realm) : List Stmt → List Statement
  | [] => []
  | s :: ss => s.denote r :: Stmt.denoteAll r ss

def Stmt.denoteOpt (r : Realm) : Option Stmt → Option Statement
  | none => none
  | some s => some (s.denote r)

def Catch.denoteOpt (r : Realm) : Option Catch → Option (Value → Statement)
  | none => none
  | some ⟨param,body⟩ => some (catchClause (CatchParam.denoteOpt r param) (body.denote r))

def Labelled.denote (r : Realm) : Labelled → Runtime.Labelled
  | .plain s => fun _ => s.denote r
  | .label name item => Runtime.labelled name (item.denote r)
  | .while test body => breakable (whileLoop r (test.denote r) (body.denote r))
  | .doWhile body test => breakable (doWhileLoop r (body.denote r) (test.denote r))
  | .for init test inc body =>
    breakable (fun labels => forLoop r (init.denote r) (test.map (·.denote r)) (inc.map (·.denote r))
      (body.denote r) labels (some (await r)))
  | .forInOf target source body kind =>
    breakable (fun labels => forInOf r (target.denote r) (source.denote r) (body.denote r)
      (kind.denote r) labels (some (await r)))
  | .initializedForIn n init source body => breakable fun labels => do
    let lhs ← resolveBinding n false
    putValue r (.ref lhs) (← (init.rhs r).evaluate r (some n))
    forInOf r (forBinding n false) (source.denote r) (body.denote r) .enumerate labels (some (await r))

def ForInit.denote (r : Realm) : ForInit → Runtime.ForInit
  | .expression x => .expression (x.map (·.denote r))
  | .variables decls => .variables (decls.denote r)
  | .lexical constant names decls => .lexical constant names (decls.denote r)

def Clause.denote (r : Realm) : Clause → CaseClause
  | ⟨selector,body⟩ => ⟨selector.denote r,body.denote r⟩

def Clause.denoteAll (r : Realm) : List Clause → List CaseClause
  | [] => []
  | c :: cs => c.denote r :: Clause.denoteAll r cs

def Cases.denote (r : Realm) : Cases → CaseBlock
  | .clauses before => ⟨Clause.denoteAll r before,none⟩
  | .withDefault before fallback after =>
    ⟨Clause.denoteAll r before,some (fallback.denote r,Clause.denoteAll r after)⟩
end

section
variable (r : Realm)

@[simp] theorem Stmt.denoteAll_eq (xs : List Stmt) :
    Stmt.denoteAll r xs = xs.map (Stmt.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Stmt.denoteAll,ih,List.map_cons]

@[simp] theorem Clause.denoteAll_eq (xs : List Clause) :
    Clause.denoteAll r xs = xs.map (Clause.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Clause.denoteAll,ih,List.map_cons]

@[simp] theorem Binding.denoteAll_eq (xs : List Binding) :
    Binding.denoteAll r xs = xs.map (Binding.denote r) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [Binding.denoteAll,ih,List.map_cons]

theorem Stmt.denoteOpt_eq (s : Option Stmt) :
    Stmt.denoteOpt r s = s.map (Stmt.denote r) := by
  cases s <;> rfl

theorem Catch.denoteOpt_eq (c : Option Catch) :
    Catch.denoteOpt r c =
      c.map (fun c => catchClause (c.param.map (CatchParam.denote r)) (c.body.denote r)) := by
  rcases c with _ | ⟨_ | _,_⟩ <;> rfl

/-- A block without declarations does not depend on the web-compatibility
flag of its declaration instantiation. -/
theorem block_undeclared (items : List Statement) (legacy : Bool) (waitFor : Option AwaitOp) :
    blockStatement r [] items legacy waitFor = blockStatement r [] items false waitFor := by
  cases items <;> rfl

theorem Dispose.denoteOpt_eq (d : Option Dispose) :
    Dispose.denoteOpt r d = d.map (Dispose.denote r) := by
  cases d <;> rfl

theorem CatchParam.denoteOpt_eq (p : Option CatchParam) :
    CatchParam.denoteOpt r p = p.map (CatchParam.denote r) := by
  cases p <;> rfl

/-- The binding denotes its initializer as an AssignmentRhs, with
NamedEvaluation for anonymous function definitions. -/
theorem Binding.denote_identifier (name : JSString) (init : Option Exp) :
    (Binding.identifier name init).denote r = .identifier name (init.map (·.rhs r)) := by
  cases init <;> rfl
end

end IR
end Ecma262.Runtime

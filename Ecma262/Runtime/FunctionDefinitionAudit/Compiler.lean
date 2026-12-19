module

public import Ecma262.Runtime.FunctionDefinitionAudit.Refinement
public import Ecma262.Runtime.ParameterAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {d : Definition k} {r : Realm} {opts : Options} {cfg : Config}
  {path : List Nat} {name : Option JSString} {ps : List Parameter} {program : ScriptBody}

def Definition.inner (d : Definition k) (cfg : Config) : Config :=
  {cfg with strict := hasUseStrictDirective d.body || cfg.strict}

def Definition.binding (d : Definition k) (cfg : Config) : Syntax.Translation (Option JSString) := do
  let some id := d.id | return none
  let node := id.node .BindingIdentifier
  unless validIdentifier (d.inner cfg).strict cfg.moduleGoal node do throw .syntaxError
  let some s := identifierStringValue node | throw .stringLimit
  return some s

def Definition.tree (d : Definition k) (cfg : Config) (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText d.span,d.params,d.body,(d.inner cfg).strict,k.async,path,.ofConfig (d.inner cfg)⟩

def declare (template : OrdinaryFunctionSyntax) (name : Option JSString) (legacy : Bool) : ScriptBody :=
  let binding := name.getD (lit "*default*")
  let create := IR.FunctionDecl.ordinary template (name.getD (lit "default"))
  let code := if legacy then IR.Stmt.legacyFunction template.path binding else .empty
  {code, variables := [.function binding create]}

def Definition.result (d : Definition k) (cfg : Config) (path : List Nat) (name : Option JSString) : Piece :=
  if k.decl then .body (declare (d.tree cfg path) name (!k.async && !cfg.strict && cfg.annexB))
  else .expr (functionExpression (d.tree cfg path) name)

def Definition.piece (d : Definition k) (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) (name : Option JSString) :=
  functionPiece path cfg d.node d.params d.body name
    (d.params.fold (compileNode r opts) (0::path)) (d.body.fold (compileNode r opts) (1::path))

def select (f : Option JSString → Syntax.Translation Piece) :
    Syntax.Translation (Option JSString) → Syntax.Translation Piece
  | .ok name => f name
  | .error err => .error err

private def checkName (strict moduleGoal : Bool) (node : Node)
    (f : Option JSString → Syntax.Translation Piece) : Syntax.Translation Piece := do
  unless validIdentifier strict moduleGoal node do throw .syntaxError
  let some name := identifierStringValue node | throw .stringLimit
  f (some name)

private theorem select_named (d : Definition k) (cfg : Config)
    (f : Option JSString → Syntax.Translation Piece) (id : Frame) (eq : d.id = some id) :
    select f (d.binding cfg) =
      checkName (d.inner cfg).strict cfg.moduleGoal (id.node .BindingIdentifier) f := by
  unfold Definition.binding checkName
  rw [eq]
  dsimp only
  cases validIdentifier (d.inner cfg).strict cfg.moduleGoal (id.node .BindingIdentifier) <;>
    cases identifierStringValue (id.node .BindingIdentifier) <;> rfl

theorem compile (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (d : Definition k) (tail : Bool) :
    d.node.fold (compileNode r opts) path cfg tail =
      select (d.piece r opts cfg path) (d.binding cfg) := by
  rcases d with ⟨_,_,_,_,_|id,_,_,_,_,_,_⟩
  · cases k <;> rfl
  · rw [select_named _ _ _ id rfl]
    cases k <;> rfl

theorem translate (ready : runtimeCoversReady d.node = true) :
    translateBody r cfg opts d.node path = (select (d.piece r opts cfg path) (d.binding cfg)) := by
  rw [translateBody,ready]
  exact compile r opts cfg path d _

def Definition.check (d : Definition k) (ps : List Parameter) (program : ScriptBody) :=
  checkOrdinaryFunction d.params d.body ps program

def Definition.bodyTranslation (d : Definition k) (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) :=
  d.body.fold (compileNode r opts) (1::path) (d.inner cfg) (Tail.functionRoot (d.inner cfg).strict d.body)

def Definition.validate (d : Definition k) (cfg : Config) (path : List Nat) (name : Option JSString)
    (params body : Syntax.Translation Piece) : Syntax.Translation Piece := do
  if k.async && containsNonterminal d.params .AwaitExpression then throw .syntaxError
  unless validLabelsFor (d.inner cfg) d.body do throw (labelError d.body)
  let .params ps ← params | throw (.unsupported d.params.symbol)
  let .body program ← body | throw (.unsupported d.body.symbol)
  unless d.check ps program do throw .syntaxError
  return d.result cfg path name

theorem piece_eq (d : Definition k) (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (name : Option JSString) :
    d.piece r opts cfg path name = d.validate cfg path name
      (DeclarationAudit.compile r opts (d.inner cfg) (0::path) d.params)
      (d.bodyTranslation r opts cfg path) := by
  cases k <;> rfl

theorem compilation (ready : runtimeCoversReady d.node = true)
    (binding : d.binding cfg = .ok name)
    (params : DeclarationAudit.compile r opts (d.inner cfg) (0::path) d.params = parsed)
    (body : d.bodyTranslation r opts cfg path = bodyResult) :
    translateBody r cfg opts d.node path = d.validate cfg path name parsed bodyResult := by
  rw [translate ready,binding]
  change d.piece _ _ _ _ _ = _
  rw [piece_eq,params,body]

end Ecma262.Runtime.FunctionDefinitionAudit

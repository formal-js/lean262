module

public import Ecma262.Runtime.Private

@[expose] public section

namespace Ecma262.Runtime
def readEnv (id : EnvId) : Program Environment := .issue (.readEnv id)
def writeEnv (id : EnvId) (env : Environment) : Program Unit := .issue (.writeEnv id env)
def newEnv (env : Environment) : Program EnvId := .issue (.newEnv env)

def objectHasBinding (r : Realm) (e : ObjectEnv) (name : JSString) : Program Bool := do
  unless ← hasProperty e.object (.str name) do return false
  unless e.isWith do return true
  if let .object u ← get e.object (.sym r.unscopablesSymbol) then
    if (← get u (.str name)).toBoolean r.options.web then return false
  return true

def objectCreateMutable (e : ObjectEnv) (name : JSString) (deletable : Bool) :=
  definePropertyOrThrow e.object (.str name)
    ⟨.data (some .undefined) (some true),some true,some deletable⟩

def objectSetMutable (e : ObjectEnv) (name : JSString) (v : Value) (strict : Bool) :
    Program Unit := do
  let existsNow ← hasProperty e.object (.str name)
  if !existsNow && strict then return ← .raise .referenceError
  set e.object (.str name) v strict

def objectInitialize (e : ObjectEnv) (name : JSString) (v : Value) :=
  objectSetMutable e name v false

def objectGetBinding (e : ObjectEnv) (name : JSString) (strict : Bool) : Program Value := do
  if ← hasProperty e.object (.str name) then return ← get e.object (.str name)
  if strict then .raise .referenceError else return .undefined

def objectDeleteBinding (e : ObjectEnv) (name : JSString) := invoke e.object (.delete (.str name))

def hasLexicalDeclaration (e : GlobalEnv) (name : JSString) := e.declarative.hasBinding name

def hasRestrictedGlobalProperty (e : GlobalEnv) (name : JSString) : Program Bool := do
  let some d ← invoke e.object.object (.own (.str name)) | return false
  return !d.configurable

def canDeclareGlobalVar (e : GlobalEnv) (name : JSString) : Program Bool := do
  if ← hasOwnProperty e.object.object (.str name) then return true
  isExtensible e.object.object

def canDeclareGlobalFunction (e : GlobalEnv) (name : JSString) : Program Bool := do
  let some d ← invoke e.object.object (.own (.str name)) | isExtensible e.object.object
  if d.configurable then return true
  match d.fields with
  | .data _ true => return d.enumerable
  | _ => return false

def createGlobalVarBinding (e : GlobalEnv) (name : JSString) (deletable : Bool) :
    Program Unit := do
  let found ← hasOwnProperty e.object.object (.str name)
  let extensible ← isExtensible e.object.object
  if !found && extensible then
    objectCreateMutable e.object name deletable
    objectInitialize e.object name .undefined

def createGlobalFunctionBinding (e : GlobalEnv) (name : JSString) (v : Value) (deletable : Bool) :
    Program Unit := do
  let obj := e.object.object
  let d ← invoke obj (.own (.str name))
  let desc : Descriptor := if d.all (·.configurable) then
      ⟨.data (some v) (some true),some true,some deletable⟩
    else ⟨.data (some v) none,none,none⟩
  definePropertyOrThrow obj (.str name) desc
  set obj (.str name) v false

def hasBinding (r : Realm) (env : Environment) (name : JSString) : Program Bool := do
  match env with
  | .declarative d => return d.hasBinding name
  | .function f => return f.hasBinding name
  | .module m => return m.hasBinding name
  | .object o => objectHasBinding r o name
  | .global g =>
    if hasLexicalDeclaration g name then return true
    objectHasBinding r g.object name

/-- An update to the declarative part preserves the other record components. -/
inductive BindingTarget where
  | localPart (d : Declarative) (wrap : Declarative → Environment)
  | property (o : ObjectEnv)
  | indirect (link : IndirectBinding)

def bindingTarget (name : JSString) : Environment → BindingTarget
  | .declarative d => .localPart d .declarative
  | .function f => .localPart f.toDeclarative (fun d => .function {f with toDeclarative := d})
  | .object o => .property o
  | .global g =>
    if hasLexicalDeclaration g name then
      .localPart g.declarative (fun d => .global {g with declarative := d})
    else .property g.object
  | .module m =>
    match m.imports name with
    | some link => .indirect link
    | none => .localPart m.toDeclarative (fun d => .module {m with toDeclarative := d})

def createBinding (id : EnvId) (name : JSString) (kind : BindingKind) : Program Unit := do
  let env ← readEnv id
  if let .global g := env then
    if hasLexicalDeclaration g name then return ← .raise .typeError
    let d := g.declarative.put name (some ⟨kind,none⟩)
    return ← writeEnv id (.global {g with declarative := d})
  match bindingTarget name env,kind with
  | .property o,.mutableBinding deletable => objectCreateMutable o name deletable
  | .localPart d wrap,_ =>
    if d.hasBinding name then return ← required none
    writeEnv id (wrap (d.put name (some ⟨kind,none⟩)))
  | _,_ => required none

def createImportBinding (id : EnvId) (name : JSString) (target : ModuleId)
    (targetName : JSString) : Program Unit := do
  let .module m ← readEnv id | required none
  if h : m.hasBinding name = false then
    writeEnv id (.module (m.createImportBinding name target targetName h))
  else required none

def initializeBinding (id : EnvId) (name : JSString) (v : Value) : Program Unit := do
  match bindingTarget name (← readEnv id) with
  | .property o => objectInitialize o name v
  | .localPart d wrap =>
    let some ⟨kind,none⟩ := d.bindings name | required none
    writeEnv id (wrap (d.put name (some ⟨kind,some v⟩)))
  | .indirect _ => required none

def setMutableBinding (id : EnvId) (name : JSString) (v : Value) (strict : Bool) :
    Program Unit := do
  match bindingTarget name (← readEnv id) with
  | .property o => objectSetMutable o name v strict
  | .localPart d wrap => writeEnv id (wrap (← Program.fromResult (d.setMutable name v strict)))
  | .indirect _ => if strict then .raise .typeError else pure ()

/-- Follow live imports at read time. A module whose environment has not
yet been instantiated is different from a missing binding in a record. -/
def getBindingValue (id : EnvId) (name : JSString) (strict : Bool) : Program Value :=
  Program.repeatFrom (id,name,strict) fun (eid,n,s) => do
    match bindingTarget n (← readEnv eid) with
    | .property o => return .inr (← objectGetBinding o n s)
    | .localPart d _ =>
      let b ← required (d.bindings n)
      let some value := b.value | .raise .referenceError
      return .inr value
    | .indirect link =>
      let some target ← Program.issue (.moduleEnv link.targetModule) | .raise .referenceError
      return .inl (target,link.targetName,true)

def deleteBinding (id : EnvId) (name : JSString) : Program Bool := do
  let env ← readEnv id
  if let .module _ := env then return ← required none
  match bindingTarget name env with
  | .property o =>
    if let .global _ := env then
      unless ← hasOwnProperty o.object (.str name) do return true
    objectDeleteBinding o name
  | .localPart d wrap =>
    if h : d.hasBinding name then
      let (removed,d') := d.delete name h
      writeEnv id (wrap d')
      return removed
    else required none
  | .indirect _ => required none

def getIdentifierReference (r : Realm) (env : Option EnvId) (name : JSString)
    (strict : Bool) : Program Reference :=
  Program.repeatFrom env fun current => do
    let some id := current | return .inr ⟨.unresolved name,strict⟩
    let e ← readEnv id
    if ← hasBinding r e name then return .inr ⟨.binding id name,strict⟩
    return .inl e.outer

def resolveBinding (name : JSString) (strict : Bool) (env : Option EnvId := none) :
    Program Reference := do
  let context ← currentContext
  let id ← required (env <|> context.lexical)
  getIdentifierReference context.realm (some id) name strict

def getThisEnvironment : Program (EnvId × Environment) := do
  let start ← required (← currentContext).lexical
  Program.repeatFrom start fun id => do
    let e ← readEnv id
    if e.hasThis then return .inr (id,e)
    return .inl (← required e.outer)

def getThisBinding : Environment → Program Value
  | .global g => return g.getThis
  | .module _ => return .undefined
  | .function f => if h : f.hasThis then Program.fromResult (f.getThis h) else required none
  | _ => required none

def resolveThisBinding : Program Value := do getThisBinding (← getThisEnvironment).2

def bindThisValue (id : EnvId) (v : Value) : Program Unit := do
  let .function f ← readEnv id | required none
  if h : f.hasThis then
    writeEnv id (.function (← Program.fromResult (f.bindThis v h)))
  else required none

def getNewTarget : Program Value := do
  let .function f := (← getThisEnvironment).2 | required none
  return (f.newTarget.map Value.object).getD .undefined

def getSuperBase (e : FunctionEnv) : Program Value := do
  let some obj := (← read e.functionObject).homeObject | return .undefined
  return protoValue (← invoke obj .getProto)

end Ecma262.Runtime

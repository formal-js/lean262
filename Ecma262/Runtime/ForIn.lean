module

public import Ecma262.Runtime.Control

@[expose] public section

namespace Ecma262.Runtime

def createForInIterator (r : Realm) (obj : ObjectId) : Program ObjectId :=
  do
    let iterator ← alloc {base := Ordinary.create (some r.forInIteratorProto), forInIterator := some {object := some obj}}
    Program.issue (.startEnumeration iterator obj)
    return iterator

def writeForIn (id : ObjectId) (state : ForInIterator) : Program Unit := do
  write id {← read id with forInIterator := some state}

def stringKeysOnly (keys : List Key) : List JSString :=
  keys.filterMap fun k => match k with | .str s => some s | .sym _ => none

/-- The private iterator removes the key before requesting a descriptor.
A non-enumerable descriptor shadows the same key on a prototype, whereas
a key removed before the descriptor lookup does not. -/
def forInNext (r : Realm) (recv : Value) : Program Value := do
  let .object id := recv | required none
  Program.repeatFrom () fun _ => do
    let state ← required (← read id).forInIterator
    let some obj := state.object | required none
    if !state.objectVisited then
      let keys ← invoke obj .ownKeys
      writeForIn id {state with objectVisited := true, remaining := state.remaining ++ stringKeysOnly keys}
      return .inl ()
    if let name :: rest := state.remaining then
      let popped := {state with remaining := rest}
      writeForIn id popped
      unless state.visited.contains name do
        if let some desc ← invoke obj (.own (.str name)) then
          writeForIn id {popped with visited := state.visited ++ [name]}
          if desc.enumerable then
            return .inr (.object (← createIterResultObject r (.string name) false))
      return .inl ()
    let proto ← invoke obj .getProto
    writeForIn id {state with object := proto, objectVisited := false}
    if proto.isNone then return .inr (.object (← createIterResultObject r .undefined true))
    return .inl ()

structure AsyncIteration where
  awaitOp : AwaitOp
  fromSync : IteratorRecord → Program IteratorRecord

def getIterator (r : Realm) (source : Value) (asyncOps : Option AsyncIteration) :
    Program IteratorRecord := do
  let some ops := asyncOps | getSyncIterator r source
  match ← getMethod r source (.sym r.asyncIteratorSymbol) with
  | some method => getIteratorFromMethod source method
  | none => ops.fromSync (← getSyncIterator r source)

def asyncIteratorClose (it : IteratorRecord) (r : Realm) (out : Outcome α) (waitFor : AwaitOp) :=
  it.closeWith r out waitFor

def ifAbruptCloseAsyncIterator (it : IteratorRecord) (r : Realm) (work : Program α)
    (waitFor : AwaitOp) : Program α := do
  match ← work.capture with
  | .ok x => return x
  | .error e => asyncIteratorClose it r (.error e) waitFor

inductive IterationKind where
  | enumerate
  | iterate
  | asyncIterate (ops : AsyncIteration)

def IterationKind.awaitOp : IterationKind → Option AwaitOp
  | .asyncIterate ops => some ops.awaitOp
  | _ => none

inductive ForTarget where
  | reference (target : Evaluation) (webCompat : Bool)
  | pattern (bindPattern : Value → Program Unit)
  | lexical (name : JSString) (constant strict : Bool) (dispose : Option DisposeKind)
  | lexicalPattern (names : List JSString) (constant : Bool) (dispose : Option DisposeKind)
      (bindPattern : InitializePattern)

def ForTarget.names : ForTarget → List JSString
  | .lexical name .. => [name]
  | .lexicalPattern ns .. => ns
  | _ => []

def forBinding (name : JSString) (strict : Bool) : ForTarget :=
  .reference (do return .ref (← resolveBinding name strict)) false

def forHeadSource (r : Realm) (names : List JSString) (source : Evaluation) : Program Value := do
  if names.isEmpty then return ← evalValue r source
  let env ← newEnv (.declarative (.create (← currentContext).lexical))
  forDeclarationInstantiation env names false
  -- The environment is restored before GetValue performs a possible read.
  let ref ← withLexicalEnvironment env source
  getValue r ref

/-- The iterator is private. Its next method consults the recorded
prototype-chain guard to determine when the reference order is obligatory. -/
def forHead (r : Realm) (names : List JSString) (source : Evaluation) (kind : IterationKind) :
    Program (Option IteratorRecord) := do
  let v ← forHeadSource r names source
  match kind with
  | .enumerate =>
    if v = .undefined ∨ v = .null then return none
    let it ← createForInIterator r (← toObject r v)
    return some (← getIteratorDirect it)
  | .iterate => return some (← getIterator r v none)
  | .asyncIterate ops => return some (← getIterator r v (some ops))

def forNext (r : Realm) (it : IteratorRecord) (kind : IterationKind) : Program (Option Value) := do
  let result ← call it.nextMethod (.object it.iterator)
  let v ← match kind.awaitOp with
    | some waitFor => waitFor result
    | none => pure result
  let obj ← requireObject v
  if ← iteratorComplete r obj then return none
  return some (← iteratorValue obj)

def closeAfterLoop (r : Realm) (it : IteratorRecord) (kind : IterationKind)
    (pending : Completion) : Statement := do
  let out : Outcome Completion := match pending with
    | .throw v => .error (.thrown v)
    | .returnValue v => .error (.returned v)
    | _ => .ok pending
  match kind with
  | .enumerate => return pending
  | .iterate => completed r (it.close r out)
  | .asyncIterate ops => completed r (asyncIteratorClose it r out ops.awaitOp)

def forDeclarationBindingInitialization (dispose : Option DisposeKind) (bindPattern : InitializePattern)
    (v : Value) (env : EnvId) : Program Unit :=
  match dispose with
  | none => bindPattern v (some env)
  | some _ => .raise .syntaxError

def forLexicalStep (r : Realm) (outer : Option EnvId) (names : List JSString)
    (constant : Bool) (bindStep : EnvId → Program Unit) (body : Statement)
    (waitFor : Option AwaitOp) : Statement := do
  let env ← newEnv (.declarative (.create outer))
  forDeclarationInstantiation env names constant
  scopeWithDisposal r env (do bindStep env; body) waitFor

def forStep (r : Realm) (outer : Option EnvId) (target : ForTarget) (v : Value)
    (body : Statement) (waitFor : Option AwaitOp) : Statement := do
  match target with
  | .reference expr webCompat =>
    let response ← expr.capture
    if webCompat then return ← .raise .referenceError
    completed r do
      putValue r (← Program.endWith response) v
      body
  | .pattern bindPattern => completed r do bindPattern v; body
  | .lexical name constant strict dispose =>
    let bindStep := fun (env : EnvId) => do
      let ref ← resolveBinding name strict
      if let some kind := dispose then addDisposableResource r env v kind
      initializeReferencedBinding ref v
    forLexicalStep r outer [name] (constant || dispose.isSome) bindStep body waitFor
  | .lexicalPattern names constant dispose bindPattern =>
    forLexicalStep r outer names (constant || dispose.isSome)
      (forDeclarationBindingInitialization dispose bindPattern v) body waitFor

def forInOfBody (r : Realm) (target : ForTarget) (body : Statement) (it : IteratorRecord)
    (kind : IterationKind) (labels : List JSString) (waitFor : Option AwaitOp) : Statement := do
  let outer := (← currentContext).lexical
  Program.repeatFrom Value.undefined fun previous => do
    let some v ← forNext r it kind | return .inr (.normal (some previous))
    let result ← forStep r outer target v body waitFor
    unless result.loopContinues labels do
      return .inr (← closeAfterLoop r it kind (result.updateEmpty previous))
    return .inl (result.value.getD previous)

def forInOf (r : Realm) (target : ForTarget) (source : Evaluation) (body : Statement)
    (kind : IterationKind) (labels : List JSString) (waitFor : Option AwaitOp := none) :
    Statement := do
  let some it ← forHead r target.names source kind | return .breakLoop none none
  forInOfBody r target body it kind labels (waitFor <|> kind.awaitOp)

theorem enumeration_never_closes (r : Realm) (it : IteratorRecord) (out : Completion) :
    closeAfterLoop r it .enumerate out = Program.done out := rfl

theorem for_in_null (r : Realm) (x : Evaluation) (body : Statement) (labels : List JSString) :
    forInOf r (.reference x false) (.done (.value .null)) body .enumerate labels =
      .done (.breakLoop none none) := rfl

end Ecma262.Runtime

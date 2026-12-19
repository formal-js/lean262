module

public import Ecma262.Runtime.FunctionCreate

@[expose] public section

namespace Ecma262.Runtime

def argumentsOwn (c : Cell) (map : ObjectId) (k : Key) : Program (Option Property) := do
  let some desc := c.base.own k | return none
  unless ← hasOwnProperty map k do return some desc
  let .data _ writable := desc.fields | required none
  return some {desc with fields := .data (← get map k) writable}

def argumentsDefine (obj : ObjectId) (c : Cell) (map : ObjectId) (k : Key)
    (desc : Descriptor) : Program Bool := do
  let mapped ← hasOwnProperty map k
  let mut updated := desc
  if mapped then
    if let .data none (some false) := desc.fields then
      updated := {desc with fields := .data (some (← get map k)) (some false)}
  unless ← saveChange obj c (c.base.defineOwnProperty k updated) do return false
  if mapped then
    match desc.fields with
    | .accessor getter setter =>
      if getter.isSome || setter.isSome then
        let _ ← invoke map (.delete k)
    | .data v writable =>
      if let some value := v then set map k value false
      if writable == some false then
        let _ ← invoke map (.delete k)
  return true

def argumentsGet (obj map : ObjectId) (k : Key) (receiver : Value) : Program Value := do
  if ← hasOwnProperty map k then get map k else ordinaryGet obj k receiver

def argumentsSet (obj map : ObjectId) (k : Key) (v receiver : Value) : Program Bool := do
  if receiver = .object obj then
    if ← hasOwnProperty map k then set map k v false
  ordinarySet obj k v receiver

def argumentsDelete (obj : ObjectId) (c : Cell) (map : ObjectId) (k : Key) : Program Bool := do
  let mapped ← hasOwnProperty map k
  let deleted ← saveChange obj c (c.base.delete k)
  if deleted && mapped then
    let _ ← invoke map (.delete k)
  return deleted

def argumentsBody (obj : ObjectId) (c : Cell) (map : ObjectId) : Method α → Option (Program α)
  | .own k => some (argumentsOwn c map k)
  | .defineOwn k d => some (argumentsDefine obj c map k d)
  | .get k recv => some (argumentsGet obj map k recv)
  | .set k v recv => some (argumentsSet obj map k v recv)
  | .delete k => some (argumentsDelete obj c map k)
  | method => ordinaryBody obj c method

def makeArgGetter (r : Realm) (name : JSString) (env : EnvId) :=
  createBuiltinFunction r (.argGetter name env) 0 (.str JSString.empty)
def makeArgSetter (r : Realm) (name : JSString) (env : EnvId) :=
  createBuiltinFunction r (.argSetter name env) 1 (.str JSString.empty)

def indexedArguments (obj : ObjectId) (args : List Value) : Program Unit := do
  for (arg,i) in args.zipIdx do
    createDataPropertyOrThrow obj (← indexKey i) arg

def argumentsLength (obj : ObjectId) (args : List Value) :=
  createNonEnumerableDataPropertyOrThrow obj lengthKey (.number (Number.ofInt args.length))

def createUnmappedArgumentsObject (r : Realm) (args : List Value) : Program ObjectId := do
  let obj ← alloc {base := Ordinary.create (some r.objectProto), parameterMap := true}
  argumentsLength obj args
  indexedArguments obj args
  createNonEnumerableDataPropertyOrThrow obj (.sym r.iteratorSymbol) (.object r.arrayValues)
  let poison := some (some r.throwTypeError)
  definePropertyOrThrow obj (key "callee") ⟨.accessor poison poison,some false,some false⟩
  return obj

/-- Duplicates are marked seen even if their final occurrence has no
corresponding actual argument. Only the last formal can be aliased. -/
def parameterMappings (names : List JSString) (length : Nat) : List (JSString × Nat) := Id.run do
  let mut seen := []
  let mut pairs := []
  for (name,i) in names.zipIdx.reverse do
    unless seen.contains name do
      seen := name :: seen
      if i < length then pairs := (name,i) :: pairs
  return pairs.reverse

def createMappedArgumentsObject (r : Realm) (fn : ObjectId) (params : List JSString)
    (args : List Value) (env : EnvId) : Program ObjectId := do
  let obj ← alloc {base := Ordinary.create (some r.objectProto), parameterMap := true}
  let map ← ordinaryObjectCreate none
  write obj {← read obj with flavor := .mappedArguments map}
  indexedArguments obj args
  argumentsLength obj args
  for (name,i) in parameterMappings params args.length do
    let g ← makeArgGetter r name env
    let s ← makeArgSetter r name env
    definePropertyOrThrow map (← indexKey i)
      ⟨.accessor (some (some g)) (some (some s)),some false,some true⟩
  createNonEnumerableDataPropertyOrThrow obj (.sym r.iteratorSymbol) (.object r.arrayValues)
  createNonEnumerableDataPropertyOrThrow obj (key "callee") (.object fn)
  return obj

theorem duplicate_missing_last (name : JSString) :
    parameterMappings [name,name] 1 = [] := by
  simp [parameterMappings, List.zipIdx]

theorem duplicate_maps_last (name : JSString) :
    parameterMappings [name,name] 2 = [(name,1)] := by
  simp [parameterMappings, List.zipIdx]

end Ecma262.Runtime

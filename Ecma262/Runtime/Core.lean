module

public import Ecma262.CollectionCost.StorageOps
public import Ecma262.Runtime.EnumerationPolicy
public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.Runtime.LocaleStringPolicy
public import Ecma262.Runtime.LocaleFormatPolicy
public import Ecma262.Runtime.ModuleResolution
public import Ecma262.Grammar.RegExpLiteral
public import Ecma262.RegExp.Escape
public import Ecma262.Runtime.RegExpTypes
public import Ecma262.Runtime.PromiseTypes
public import Ecma262.Memory.Waiters
public import Ecma262.Runtime.DisposableIds
public import Ecma262.Runtime.WeakIds
public import Ecma262.Runtime.HelperTypes
public import Ecma262.Runtime.IteratorEagerIds
public import Ecma262.Runtime.ArrayBufferIds
public import Ecma262.Runtime.TypedMethodIds
public import Ecma262.Runtime.DataViewIds
public import Ecma262.TimeZone
public import Ecma262.Runtime.LocalDateIds
public import Ecma262.Runtime.MathMethodIds
public import Ecma262.Runtime.ParseIntPolicy
public import Ecma262.Grammar.ParseText
public import Ecma262.Runtime.ArrayMethod
public import Ecma262.Runtime.SortTypes
public import Ecma262.Runtime.AnnexStringIds
public import Ecma262.Runtime.StringMethodIds
public import Ecma262.Properties
public import Ecma262.Comparison
public import Ecma262.Environment
public import Ecma262.Collections

@[expose] public section

namespace Ecma262.Runtime

/-- Typed internal methods. The result index forces a handler to return a
value in the specified domain or to propagate an abrupt completion. -/
inductive Method : Type → Type where
  | getProto : Method (Option ObjectId)
  | setProto (proto : Option ObjectId) : Method Bool
  | extensible : Method Bool
  | prevent : Method Bool
  | own (key : Key) : Method (Option Property)
  | defineOwn (key : Key) (d : Descriptor) : Method Bool
  | has (key : Key) : Method Bool
  | get (key : Key) (receiver : Value) : Method Value
  | set (key : Key) (v receiver : Value) : Method Bool
  | delete (key : Key) : Method Bool
  | ownKeys : Method (List Key)
  | call (receiver : Value) (args : List Value) : Method Value
  | construct (args : List Value) (newTarget : ObjectId) : Method ObjectId
  | isArray : Method Bool
  | protoCycle (target : ObjectId) : Method Bool

inductive MapMethod where
  | clear | delete | iter (kind : Collections.IterKind) | forEach | get
  | getOrInsert | getOrInsertComputed | has | set | size

inductive SetMethod where
  | add | clear | delete | iter (pairs : Bool) | forEach | has | size
  | combine (op : Collections.SetOp)

inductive ReflectMethod where
  | apply | construct | defineProperty | deleteProperty | get | getOwnPropertyDescriptor
  | getPrototypeOf | has | isExtensible | ownKeys | preventExtensions | set | setPrototypeOf

inductive ObjectMethod where
  | assign | create | defineProperties | defineProperty | entries | freeze | fromEntries
  | getOwnPropertyDescriptor | getOwnPropertyDescriptors | getOwnPropertyNames
  | getOwnPropertySymbols | getPrototypeOf | groupBy | hasOwn | is | isExtensible
  | isFrozen | isSealed | keys | preventExtensions | seal | setPrototypeOf | values

inductive ObjectProtoMethod where
  | hasOwnProperty | isPrototypeOf | propertyIsEnumerable | toLocaleString | toString
  | valueOf | getProto | setProto | defineGetter | defineSetter | lookupGetter | lookupSetter

inductive ErrorKind where
  | base | eval | native (fault : Fault) | aggregate | suppressed
  deriving DecidableEq

inductive GlobalFunction where
  | decodeURI | decodeURIComponent | encodeURI | encodeURIComponent
  | isFinite | isNaN | parseInt | parseFloat | escape | unescape
  deriving DecidableEq

inductive ImportClosure where
  | reject (cap : PromiseCapability)
  | linkAndEvaluate (m : ModuleId) (cap : PromiseCapability) (onRejected : ObjectId)
  | fulfilled (m : ModuleId) (cap : PromiseCapability)

inductive GeneratorMethod where
  | next | returnValue | throwValue
  deriving DecidableEq

inductive Builtin where
  | localeCompare | localeLower | localeUpper | localeFormat (op : LocaleFormatMethod)
  | defaultClassConstructor
  | generatorFunctionCtor (asynchronous : Bool)
  | generatorMethod (asynchronous : Bool) (method : GeneratorMethod)
  | generatorAwaitReturn (generator : ObjectId) (reject : Bool)
  | atomicWait (asynchronous : Bool) | atomicNotify
  | importClosure (op : ImportClosure)
  | promiseCtor | promiseMethod (op : PromiseMethod) | promiseCombine (kind : Combinator)
  | promiseClosure (op : PromiseClosure) | asyncIterator (op : AsyncIteratorMethod)
  | weakCtor (kind : WeakKind) | weak (op : WeakMethod)
  | disposableCtor (asyncMode : Bool) | disposable (asyncMode : Bool) (op : DisposableMethod)
  | disposeAdopt (fn : ObjectId) (v : Value) | disposeSyncAdapter (fn : ObjectId)
  | iteratorCtor | iteratorEager (op : IteratorEagerMethod)
  | iteratorLazy (op : IteratorLazyMethod) | iteratorZip (keyed : Bool)
  | helperNext | helperReturn
  | arrayBufferCtor (shared : Bool) | arrayBuffer (op : ArrayBufferMethod)
  | dataViewCtor | dataView (op : DataViewMethod) | uint8 (op : Uint8Method)
  | typedArrayCtor (element : Option Buffer.Element) | typedMethod (op : TypedMethod)
  | atomics (op : AtomicMethod)
  | globalFn (op : GlobalFunction)
  | arrayCtor | arrayFrom | arrayFromAsync | arrayOf | arrayIsArray | arrayToString
  | arrayIter (kind : Collections.IterKind) | arrayNext
  | array (op : ArrayMethod)
  | sort (typed copy : Bool)
  | stringIter | stringNext
  | legacyString (op : LegacyStringMethod)
  | stringCtor | stringStatic (op : StringStatic) | stringMethod (op : StringMethod)
  | jsonIsRaw | jsonParse | jsonRaw | jsonStringify
  | argGetter (name : JSString) (env : EnvId)
  | argSetter (name : JSString) (env : EnvId)
  | errorCtor (kind : ErrorKind) | errorIsError | errorString
  | objectCtor | proxyCtor | proxyRevocable
  | reflect (method : ReflectMethod)
  | objectStatic (method : ObjectMethod)
  | objectProto (method : ObjectProtoMethod)
  | throwTypeError
  | functionCtor | asyncFunctionCtor | functionString | eval
  | functionProto | functionApply | functionCall | functionBind | functionHasInstance
  | math (op : MathMethod) | mathRandom
  | moduleFulfilled (m : ModuleId) | moduleRejected (m : ModuleId)
  | regExpCtor | regExpMethod (op : RegExpMethod) | stringPattern (op : StringPatternMethod)
  | stringLower | stringUpper | normalize
  | dateCtor | dateNow | dateParse | dateUTC
  | date (op : DateMethod) | localDate (op : LocalDateMethod)
  | booleanCtor | booleanValue | booleanString
  | numberCtor | numberValue | numberString | numberFixed | numberExponential | numberPrecision
  | numberIsNaN | numberIsFinite | numberIsInteger | numberIsSafe
  | bigintCtor | bigintValue | bigintString | bigintAsIntN | bigintAsUintN
  | symbolCtor | symbolFor | symbolKeyFor | symbolDescription | symbolString | symbolValue
  | mapCtor | setCtor | mapGroupBy | species
  | map (method : MapMethod) | set (method : SetMethod)
  | mapNext | setNext | iteratorIdentity | forInNext
  | fromEntriesAdder (target : ObjectId)

inductive ScriptOrModule where
  | script (identity : Nat)
  | module (identity : ModuleId)
  deriving DecidableEq

inductive ThisMode where
  | lexical | strict | global
  deriving DecidableEq

inductive ConstructorKind where
  | base | derived
  deriving DecidableEq

/-- The same parse node keeps its identity across repeated closure instantiations.
Even roots identify Script Records. Odd roots are allocated by dynamic compilation. -/
structure TemplateSite where
  root : Nat
  path : List Nat
  deriving DecidableEq

/-- The grammar of the source that supplied this code is independent
of the ScriptOrModule active when its closure was created. In particular,
eval and dynamic constructors can be invoked from a module. -/
structure SourceFlags where
  moduleGoal : Bool := false
  annexB : Bool := false

def SourceFlags.ofConfig (cfg : Grammar.Config) : SourceFlags :=
  ⟨cfg.moduleGoal,cfg.annexB⟩

structure FunctionSlots where
  sourceFlags : SourceFlags := {}
  asynchronous : Bool := false
  site : TemplateSite := ⟨0,[]⟩
  sourceText : Grammar.Source
  params : Grammar.Node
  code : Grammar.Node
  strict : Bool
  thisMode : ThisMode
  scope : EnvId
  privateEnv : Option PrivateEnv
  origin : Option ScriptOrModule
  classConstructor : Bool := false
  fieldInitializerName : Option (Key ⊕ PrivateName) := none

inductive Flavor where
  | moduleNamespace (m : ModuleId) (names : List JSString)
  | ordinary
  | hostExotic
  | immutablePrototype
  | array
  | string (text : JSString)
  | proxy (pair : Option (ObjectId × ObjectId))
  | bound (target : ObjectId) (boundThis : Value) (boundArgs : List Value)
  | revoker (proxy : Option ObjectId)
  | builtin (code : Builtin)
  | function (slots : FunctionSlots)
  | mappedArguments (map : ObjectId)
  | unbackedTypedArray

inductive Box where
  | number (n : Number)
  | boolean (b : Bool)
  | bigint (z : Int)
  | symbol (s : SymbolId)

/-- Intrinsic identities belong to a realm. No choice of host object is
hardwired into the definitions of conversion or method dispatch. -/
structure Realm where
  hostDefined : Option Nat := none
  agentSignifier : Nat := 0
  localeStringPolicy : LocaleStringPolicy := {}
  localeFormatPolicy : LocaleFormatPolicy
  generatorNext : ObjectId
  generatorFunctionProto : Bool → ObjectId
  generatorFunctionConstructor : Bool → ObjectId
  generatorProto : Bool → ObjectId
  promiseConstructor : ObjectId
  promiseProto : ObjectId
  asyncIteratorProto : ObjectId
  asyncFromSyncIteratorProto : ObjectId
  weakConstructor : WeakKind → ObjectId
  weakProto : WeakKind → ObjectId
  disposableConstructor : Bool → ObjectId
  disposableProto : Bool → ObjectId
  iteratorConstructor : ObjectId
  wrapForValidIteratorProto : ObjectId
  iteratorHelperProto : ObjectId
  arrayBufferConstructor : ObjectId
  arrayBufferProto : ObjectId
  sharedArrayBufferConstructor : ObjectId
  sharedArrayBufferProto : ObjectId
  typedArrayConstructor : ObjectId
  typedArrayProto : ObjectId
  typedConstructor : Buffer.Element → ObjectId
  typedProto : Buffer.Element → ObjectId
  dataViewConstructor : ObjectId
  dataViewProto : ObjectId
  atomicsObject : ObjectId
  localizedListSeparator : JSString := ⟨[44], by decide⟩
  identity : Nat
  errorConstructor : ErrorKind → ObjectId
  errorProto : ErrorKind → ObjectId
  disposeSymbol : SymbolId
  asyncDisposeSymbol : SymbolId
  objectConstructor : ObjectId
  objectToString : ObjectId
  globalFunction : GlobalFunction → ObjectId
  proxyConstructor : ObjectId
  reflectObject : ObjectId
  throwTypeError : ObjectId
  arrayConstructor : ObjectId
  arrayValues : ObjectId
  arrayIteratorProto : ObjectId
  stringConstructor : ObjectId
  stringIteratorProto : ObjectId
  jsonObject : ObjectId
  mapConstructor : ObjectId
  setConstructor : ObjectId
  mapProto : ObjectId
  setProto : ObjectId
  iteratorProto : ObjectId
  forInIteratorProto : ObjectId
  mapIteratorProto : ObjectId
  setIteratorProto : ObjectId
  options : RealmOptions
  parseIntPolicy : ParseIntPolicy := {}
  objectProto : ObjectId
  asyncFunctionConstructor : ObjectId
  asyncFunctionProto : ObjectId
  functionConstructor : ObjectId
  evalFunction : ObjectId
  functionProto : ObjectId
  booleanProto : ObjectId
  dateConstructor : ObjectId
  dateProto : ObjectId
  timeZone : TimeZone.System := TimeZone.utcOnly
  timeZoneName : Number → Option JSString := fun _ => none
  dateFallback : JSString → Option Date.Time := fun _ => none
  mathObject : ObjectId
  mathPolicy : MathPolicy
  numberConstructor : ObjectId
  booleanConstructor : ObjectId
  bigintConstructor : ObjectId
  symbolConstructor : ObjectId
  regExpConstructor : ObjectId
  regExpProto : ObjectId
  regExpStringIteratorProto : ObjectId
  matchAllSymbol : SymbolId
  searchSymbol : SymbolId
  numberProto : ObjectId
  stringProto : ObjectId
  bigintProto : ObjectId
  symbolProto : ObjectId
  arrayProto : ObjectId
  globalObject : ObjectId
  globalEnv : EnvId
  matchSymbol : SymbolId
  isConcatSpreadableSymbol : SymbolId
  replaceSymbol : SymbolId
  splitSymbol : SymbolId
  tagSymbol : SymbolId
  speciesSymbol : SymbolId
  hasInstanceSymbol : SymbolId
  iteratorSymbol : SymbolId
  asyncIteratorSymbol : SymbolId
  unscopablesSymbol : SymbolId
  browser : Bool
  /-- Used only on the implementation-approximated branch of Number::exponentiate. -/
  power : Number → Number → Number

inductive PrivateMethod where
  | method (value : Value)
  | accessor (getter setter : Accessor)

inductive PrivateElement where
  | field (value : Value)
  | nonField (method : PrivateMethod)

structure ClassFieldDefinition where
  name : Key ⊕ PrivateName
  initializer : Option ObjectId

structure ForInIterator where
  object : Option ObjectId
  objectVisited : Bool := false
  visited : List JSString := []
  remaining : List JSString := []
  /-- An implementation-private queue used only after reference order
  has been released. In buffered mode the ordinary cursor is disabled. -/
  buffered : Option Enumeration.Frontier := none

structure ArrayIterator where
  target : Option ObjectId
  index : Nat := 0
  kind : Collections.IterKind

structure FinalizationCell where
  target : Option Value
  held : Value
  token : Option Value

structure FinalizationSlots where
  callback : JobCallback
  cells : List FinalizationCell := []

structure HelperSlots where
  realm : Realm
  origin : Option ScriptOrModule
  status : HelperStatus

inductive GeneratorState where
  | suspendedStart | suspendedYield | executing | drainingQueue | completed
  deriving DecidableEq

structure GeneratorRequest where
  method : GeneratorMethod
  value : Value
  capability : PromiseCapability

structure GeneratorSlots where
  asynchronous : Bool
  brand : Option JSString := none
  state : GeneratorState := .suspendedStart
  queue : List GeneratorRequest := []

structure Cell where
  /-- Additional named slots allocated with their default undefined value.
  Initialized, typed payloads have dedicated fields below. -/
  undefinedSlots : List String := []
  builtinSourceText : Option Grammar.Source := none
  generatorSlots : Option GeneratorSlots := none
  promise : Option PromiseSlots := none
  syncIterator : Option IteratorRecord := none
  helper : Option HelperSlots := none
  wrappedIterator : Option IteratorRecord := none
  weakMapStorage : Option (CollectionCost.Storage Value) := none
  weakSetStorage : Option (CollectionCost.Storage Unit) := none
  weakRefTarget : Option (Option Value) := none
  finalization : Option FinalizationSlots := none
  disposable : Option DisposableSlots := none
  asyncDisposable : Option DisposableSlots := none
  buffer : Option BufferSlots := none
  /-- Between AllocateTypedArray and attachment the element determines
  [[TypedArrayName]] and [[ContentType]]. [[ViewedArrayBuffer]] is
  present and undefined. The size slots are zero unless still listed
  among undefinedSlots during length-based allocation. -/
  pendingTyped : Option Buffer.Element := none
  typedArray : Option TypedArraySlots := none
  dataView : Option DataViewSlots := none
  arrayIterator : Option ArrayIterator := none
  isRawJSON : Bool := false
  forInIterator : Option ForInIterator := none
  privateElements : List (PrivateName × PrivateElement) := []
  privateMethods : List (PrivateName × PrivateMethod) := []
  fields : List ClassFieldDefinition := []
  homeObject : Option ObjectId := none
  initialName : Option JSString := none
  base : Ordinary
  flavor : Flavor := .ordinary
  callable : Bool := false
  constructor : Bool := false
  constructorKind : ConstructorKind := .base
  realm : Option Realm := none
  primitive : Option Box := none
  mapStorage : Option (CollectionCost.Storage Value) := none
  setStorage : Option (CollectionCost.Storage Unit) := none
  regExp : Option RegExp.Slots := none
  regExpIterator : Option RegExpIterator := none
  parameterMap : Bool := false
  errorData : Bool := false
  dateValue : Option Number := none

/-- The specification slots expose their original lists. Internal storage
is identified by agreement on every entry and every hole. -/
def Cell.mapData (c : Cell) : Option Collections.MapData :=
  c.mapStorage.map CollectionCost.Storage.view
def Cell.setData (c : Cell) : Option Collections.SetData :=
  c.setStorage.map CollectionCost.Storage.view
def Cell.weakMapData (c : Cell) : Option Collections.MapData :=
  c.weakMapStorage.map CollectionCost.Storage.view
def Cell.weakSetData (c : Cell) : Option Collections.SetData :=
  c.weakSetStorage.map CollectionCost.Storage.view

def Cell.enumerationView (c : Cell) : Enumeration.View :=
  ⟨c.base,match c.flavor with
    | .proxy _ | .moduleNamespace .. | .hostExotic | .unbackedTypedArray => true
    | _ => c.typedArray.isSome⟩

def Cell.hasErrorData (cell : Cell) : Bool :=
  cell.errorData || cell.undefinedSlots.contains "ErrorData"

/-- RegExpAlloc installs the slot before RegExpInitialize supplies its value. -/
def Cell.regExpMatcher (cell : Cell) : Bool :=
  cell.regExp.isSome || cell.undefinedSlots.contains "RegExpMatcher"

structure ExecutionContext where
  legacyFunctions : List (List Nat) := []
  templateRoot : Nat := 0
  generator : Option ObjectId := none
  realm : Realm
  function : Option ObjectId := none
  origin : Option ScriptOrModule := none
  lexical : Option EnvId := none
  variableEnv : Option EnvId := none
  privateEnv : Option PrivateEnv := none

/-- The head runs and all lower contexts are suspended. -/
abbrev ContextStack := List ExecutionContext

def getActiveScriptOrModule (stack : ContextStack) := stack.findSome? (·.origin)
def getGlobalObject (context : ExecutionContext) := context.realm.globalObject

inductive ModuleStatus where
  | new | unlinked | linking | linked | evaluating | evaluatingAsync | evaluated
  deriving DecidableEq, Repr

inductive AsyncOrder where
  | unset | order (i : Nat) | done
  deriving DecidableEq, Repr

inductive ModuleCode where
  | source (tree : Grammar.Node) (entries : Grammar.ModuleSyntax) (tla : Bool)
  | synthetic (names : List JSString) (steps : Nat)
  | defaultExport (value : Value)

structure ModuleRecord where
  realm : Realm
  code : ModuleCode
  hostDefined : Option Nat := none
  environment : Option EnvId := none
  namespaceObject : Option ObjectId := none
  context : Option ExecutionContext := none
  importMeta : Option ObjectId := none
  status : ModuleStatus := .new
  loaded : List Grammar.LoadedModuleRequest := []
  failedRequests : List Grammar.ModuleRequest := []
  jsonSource : Option JSString := none
  dfsAncestorIndex : Option Nat := none
  cycleRoot : Option ModuleId := none
  asyncEvaluationOrder : AsyncOrder := .unset
  topLevelCapability : Option PromiseCapability := none
  asyncParentModules : List ModuleId := []
  pendingAsyncDependencies : Option Nat := none
  evaluationError : Option Value := none

def ModuleRecord.cyclic (x : ModuleRecord) : Bool :=
  match x.code with | .source .. => true | _ => false

def ModuleRecord.requests (x : ModuleRecord) : List Grammar.ModuleRequest :=
  match x.code with | .source _ entries _ => entries.requests | _ => []

def ModuleRecord.hasTLA (x : ModuleRecord) : Bool :=
  match x.code with | .source _ _ tla => tla | _ => false

def ModuleRecord.view (x : ModuleRecord) : ModuleView :=
  match x.code with
  | .source _ entries _ => .source (Grammar.partitionExports entries.imports entries.exports) x.loaded
  | .synthetic names _ => .synthetic names
  | .defaultExport _ => .synthetic [⟨[100,101,102,97,117,108,116],by decide⟩]

structure GraphLoadingState where
  isLoading : Bool := true
  pendingModulesCount : Nat := 1
  visited : List ModuleId := []
  capability : PromiseCapability
  hostDefined : Option Nat := none

structure LoadRequest where
  referrer : ModuleId
  request : Grammar.ModuleRequest
  state : Nat
  hostDefined : Option Nat

/-- ScriptRecord identities come from the Script evaluation entry point.
Realm identities occupy a separate namespace, even for numerically equal IDs. -/
inductive ImportReferrer where
  | script (id : Nat)
  | realm (id : Nat)
  | module (id : ModuleId)
  deriving DecidableEq

/-- LoadedModules is stored in the heap at ImportReferrer.script id, so
dynamic loads can update it while retaining the original Script Record. -/
structure ScriptRecord where
  realm : Realm
  code : Grammar.Node
  hostDefined : Option Nat := none

structure ImportHistory where
  loaded : List Grammar.LoadedModuleRequest := []
  failed : List Grammar.ModuleRequest := []

structure DynamicLoadRequest where
  referrer : ImportReferrer
  request : Grammar.ModuleRequest
  capability : PromiseCapability

abbrev ModuleCompletion := Except Value ModuleId

structure RegistryEntry where
  key : JSString
  symbol : SymbolId
  deriving DecidableEq

structure ScheduledPromiseJob where
  job : PromiseJob
  realm : Option Realm
  origin : Option ScriptOrModule

structure ScheduledWaitTimeout where
  realm : Realm
  key : Memory.Waiters.Key
  record : Memory.Waiters.Record
  delay : Number

inductive Abrupt where
  /-- A generator resumed by return can exit from an expression. This
  completion crosses expression-level scopes until a statement handles it. -/
  | returned (v : Value)
  | fault (e : Fault)
  | thrown (v : Value)
  deriving DecidableEq
abbrev Outcome (α : Type) := Except Abrupt α

def lengthKey : Key := .str ⟨[108,101,110,103,116,104],by decide⟩
def arrayLength (c : Cell) (n : Nat) (w : Bool) : Prop :=
  n < 2^32 ∧ c.base.own lengthKey =
    some ⟨.data (.number (Number.ofInt n)) w,false,false⟩

inductive CompilationKind where | direct | indirect | function

structure Compilation where
  realm : Realm
  params : List JSString
  body : JSString
  source : JSString
  kind : CompilationKind
  paramArgs : List Value
  bodyArg : Value

inductive SuspensionPoint where
  | awaitAt (id : Nat)
  | yielding (value : Value)

inductive GeneratorResult where
  | finish (result : Completion)
  | paused (point : SuspensionPoint)

inductive Command : Type → Type 1 where
  | makeJobCallback (fn : ObjectId) : Command (Option Nat)
  | enterJobCallback (cb : JobCallback) (recv : Value) (args : List Value) : Command (Option Nat)
  | leaveJobCallback (cb : JobCallback) (recv : Value) (args : List Value) (saved : Option Nat)
      (out : Outcome Value) : Command Unit
  | startEnumeration (iterator target : ObjectId) : Command Unit
  | enumerationChoice (iterator : ObjectId) : Command (Enumeration.Guard × Option Enumeration.Policy)
  | newPrivateName (description : JSString) : Command PrivateName
  | generatorKind : Command (Option Bool)
  | sortNext (obj : ObjectId) (items : List Value) (history : List (Sort.Event items.length)) :
      Command (Sort.Decision items.length)
  | yieldValue (value : Value) : Command Value
  | driveGenerator (g : ObjectId) (input : Outcome Value) : Command GeneratorResult
  | discardGenerator (g : ObjectId) : Command Unit
  | claimGeneratorAwait (i : Nat) : Command (Option ObjectId)
  | escapePattern (slots : RegExp.Slots) : Command JSString
  | literalValid (annexB : Bool) (literal : Grammar.Node) : Command Bool
  | parsePattern (annexB : Bool) (s flags : JSString) : Command (Option Grammar.Node)
  | matchPattern (slots : RegExp.Slots) (s : JSString) (index : Nat) : Command (Option RegExp.MatchResult)
  | newTemplateRoot : Command Nat
  | templateObject (realm : Realm) (site : TemplateSite) : Command (Option ObjectId)
  | cacheTemplate (realm : Realm) (site : TemplateSite) (obj : ObjectId) : Command Unit
  | reserveSuspension : Command Nat
  | suspendAt (index : Nat) : Command Value
  | resumeAsync (index : Nat) (response : Outcome Value) : Command Unit
  | newRecord (p : PromiseRecord) : Command RecordId
  | readRecord (key : RecordId) : Command PromiseRecord
  | writeRecord (key : RecordId) (p : PromiseRecord) : Command Unit
  | enqueuePromise (job : PromiseJob) (realm : Option Realm) : Command Unit
  | trackRejection (obj : ObjectId) (handled : Bool) : Command Unit
  | keepAlive (v : Value) : Command Unit
  | clearKept : Command Unit
  | chooseCleared (cells : List FinalizationCell) : Command (Option Nat)
  | cleanupError (v : Value) : Command Unit
  | agent : Command AgentSettings
  | agentSignifier : Command Nat
  | agentCanSuspend : Command Bool
  | waitPadding : Command Memory.Waiters.Time
  | waiter (op : Memory.Waiters.Op α) : Command α
  | resumeWait (key : Memory.Waiters.Key) (record : Memory.Waiters.Record) :
      Command Memory.Waiters.Result
  | enqueueWaitTimeout (realm : Realm) (key : Memory.Waiters.Key)
      (record : Memory.Waiters.Record) (delay : Number) : Command Unit
  | pause : Command Unit
  | canAllocate (size : Nat) (shared : Bool) : Command Bool
  | newSharedBlock (size : Nat) : Command Nat
  | recordWrite (r : Memory.Region) (order : Memory.Order) (noTear : Bool)
      (bytes : Memory.Bytes) : Command Unit
  | recordRead (r : Memory.Region) (sc noTear : Bool) : Command Memory.Bytes
  | compareExchange (r : Memory.Region) (expected replacement : Memory.Bytes) : Command Memory.Bytes
  | recordRMW (r : Memory.Region) (bytes : Memory.Bytes)
      (op : Memory.Bytes → Memory.Bytes → Memory.Bytes) : Command Memory.Bytes
  | now : Command Date.Time
  | sourceAvailable (fn : ObjectId) : Command Bool
  | nativeText (fn : ObjectId) (name : Option JSString) : Command JSString
  | codeForEval (o : ObjectId) : Command (Option JSString)
  | debugAction : Command Completion
  | ensureCompile (request : Compilation) : Command Unit
  | parse (cfg : Grammar.Config) (goal : Grammar.NT) (params : List Grammar.Argument)
      (source : Grammar.Source) : Command (Option Grammar.Node)
  | outsideFragment (nt : Option Grammar.NT) : Command α
  | directEval (r : Realm) (v : Value) (strict : Bool) : Command Value
  | contexts : Command ContextStack
  | replaceContexts (stack : ContextStack) : Command Unit
  /-- Replace the running context while preserving all callers. -/
  | replaceTop (ctx : ExecutionContext) : Command Unit
  | random (realm : Nat) : Command Number
  | newSymbol (desc : Option JSString) : Command SymbolId
  | registry : Command (List RegistryEntry)
  /-- The last two state changes in Symbol.for. There is no intervening
  call, job or other observable action between allocation and insertion. -/
  | register (key : JSString) : Command SymbolId
  | wellKnown (entry : RegistryEntry) : Command Unit
  | description (id : SymbolId) : Command (Option JSString)
  | read (obj : ObjectId) : Command Cell
  | readArray (obj : ObjectId) : Command (Cell × Nat × Bool)
  | write (obj : ObjectId) (cell : Cell) : Command Unit
  | registerRealm (realm : Realm) : Command Unit
  | newIntrinsic (obj : ObjectId) (cell : Cell) : Command Unit
  | newObject (cell : Cell) : Command ObjectId
  | resolve (slot : Option α) : Command α
  | resizeBuffer (obj : ObjectId) (length : Nat) : Command Bool
  | growBuffer (obj : ObjectId) (length : Nat) : Command Bool
  | hostEnsure (obj : ObjectId) : Command Unit
  | newModule (x : ModuleRecord) : Command ModuleId
  | readModule (m : ModuleId) : Command ModuleRecord
  | writeModule (m : ModuleId) (x : ModuleRecord) : Command Unit
  | incrementModuleOrder : Command Nat
  | resolveExport (m : ModuleId) (name : JSString) : Command Resolution
  | exportedNames (m : ModuleId) : Command (List JSString)
  | moduleNamespace (m : ModuleId) : Command (Option ObjectId)
  | cacheNamespace (m : ModuleId) (obj : ObjectId) : Command Unit
  | newLoadingState (x : GraphLoadingState) : Command Nat
  | readLoadingState (id : Nat) : Command GraphLoadingState
  | writeLoadingState (id : Nat) (x : GraphLoadingState) : Command Unit
  | requestModule (req : LoadRequest) : Command Unit
  | takeRequest (id : Nat) : Command LoadRequest
  | requestDynamic (req : DynamicLoadRequest) : Command Unit
  | takeDynamicRequest (index : Nat) : Command DynamicLoadRequest
  | newScript (record : ScriptRecord) : Command Nat
  | readScript (id : Nat) : Command ScriptRecord
  | readImportHistory (referrer : ImportReferrer) : Command ImportHistory
  | writeImportHistory (referrer : ImportReferrer) (history : ImportHistory) : Command Unit
  | hostLoadImportedModule (referrer : ImportReferrer) (request : Grammar.ModuleRequest)
      (hostDefined : Option Nat) : Command (Option ModuleCompletion)
  | getImportMetaProperties (m : ModuleId) : Command (List (Key × Value))
  | finalizeImportMeta (obj : ObjectId) (m : ModuleId) : Command Unit
  | supportedAttributes : Command (List JSString)
  | syntheticSteps (steps : Nat) (m : ModuleId) : Command Unit
  | moduleEnv (m : ModuleId) : Command (Option EnvId)
  | newGlobalEnv (id : EnvId) (g : GlobalEnv) : Command Unit
  | newEnv (e : Environment) : Command EnvId
  | readEnv (env : EnvId) : Command Environment
  | writeEnv (env : EnvId) (e : Environment) : Command Unit
  | invoke (obj : ObjectId) (method : Method α) : Command α
  | string (us : Units) : Command JSString
  | shortestDecimal (m : Magnitude) : Command { w : Number.Numeral //
      w.represents decimal m ∧ ∀ y : Number.Numeral, y.represents decimal m → w.k ≤ y.k }
  | format (n : Number) (base : Radix) : Command { s : JSString // n.ToString base s }
  | bigText (z : Int) (base : Radix) : Command { s : JSString // BigInt.ToString z base s }

  /-- The referent has already been obtained from [[WeakRefTarget]].
  Keep the operation distinct from adding a new WeakRef's target. -/
  | derefTarget (v : Value) : Command Value

/-- No budget or depth bound. Cycles and unbounded recursion are expressed
by method invocations in the reduction relation, not by Lean recursion. -/
inductive Program : Type → Type 1 where
  | saveGenerator (g : ObjectId) (ctx : ExecutionContext) (body : Program Completion)
      (resumeNext : Outcome Unit → Program α) : Program α
  | startAsync (ctx : ExecutionContext) (cap : PromiseCapability) (body : Program Completion)
      (resumeNext : Outcome Unit → Program α) : Program α
  | endWith (result : Outcome α) : Program α
  | step {β : Type} (cmd : Command β) (resumeNext : Outcome β → Program α) : Program α

  | loop {σ β : Type} (initial : σ) (body : σ → Program (σ ⊕ β))
      (resumeNext : Outcome β → Program α) : Program α

namespace Program
def repeatFrom (initial : σ) (body : σ → Program (σ ⊕ β)) : Program β :=
  .loop initial body .endWith
def done (x : α) : Program α := .endWith (.ok x)
def fail (e : Abrupt) : Program α := .endWith (.error e)
def raise (e : Fault) : Program α := fail (.fault e)
def issue (cmd : Command α) : Program α := .step cmd .endWith
def bind (p : Program α) (k : α → Program β) : Program β :=
  match p with
  | .endWith (.ok x) => k x
  | .endWith (.error e) => .fail e
  | .step cmd next => .step cmd (fun r => bind (next r) k)
  | .saveGenerator g ctx task next => .saveGenerator g ctx task (fun r => bind (next r) k)
  | .startAsync c cap task next => .startAsync c cap task (fun r => bind (next r) k)
  | .loop s body next => .loop s body (fun r => bind (next r) k)
instance : Monad Program where
  pure := done
  bind := bind

def capture (p : Program α) : Program (Outcome α) :=
  match p with
  | .endWith r => .done r
  | .step cmd next => .step cmd (fun r => capture (next r))
  | .saveGenerator g ctx task next => .saveGenerator g ctx task (fun r => capture (next r))
  | .startAsync c cap task next => .startAsync c cap task (fun r => capture (next r))
  | .loop s body next => .loop s body (fun r => capture (next r))

def fromResult (r : Result α) : Program α :=
  match r with | .ok x => .done x | .error e => .raise e

theorem bind_assoc (p : Program α) (g : α → Program β) (f : β → Program γ) :
    bind (bind p g) f = bind p (fun a => bind (g a) f) := by
  induction p with
  | endWith r => cases r <;> rfl
  | step cmd k ih => simp [bind, ih]
  | saveGenerator g ctx task next _ ih => simp [bind, ih]
  | startAsync c cap task next _ ih => simp [bind, ih]
  | loop s body k _ ih => simp [bind, ih]
end Program

/-- Extract a slot at a specification assertion. An absent slot has no
execution rule here. Observable missing-value cases must be handled first. -/
def required (slot : Option α) : Program α := .issue (.resolve slot)

def readModule (m : ModuleId) : Program ModuleRecord := .issue (.readModule m)
def writeModule (m : ModuleId) (x : ModuleRecord) : Program Unit := .issue (.writeModule m x)
def read (o : ObjectId) : Program Cell := .issue (.read o)
def write (o : ObjectId) (c : Cell) : Program Unit := .issue (.write o c)
def alloc (c : Cell) : Program ObjectId := .issue (.newObject c)
def invoke (o : ObjectId) (m : Method α) : Program α := .issue (.invoke o m)

/-- Suspension retains the continuation of the exact computation, including
its loop position, completion handlers, and lexical environment. -/
structure AsyncSuspension where
  context : ExecutionContext
  capability : PromiseCapability
  resume : Outcome Value → Program Completion

def resumeLoop (part : Program (σ ⊕ β)) (body : σ → Program (σ ⊕ β))
    (next : Outcome β → Program α) : Program α := do
  match ← part.capture with
  | .error e => next (.error e)
  | .ok (.inl s) => .loop s body next
  | .ok (.inr v) => next (.ok v)

def asyncSettlement (cap : PromiseCapability) (result : Completion) : Program Value :=
  match result with
  | .normal _ => invoke cap.resolve (.call .undefined [.undefined])
  | .returnValue v => invoke cap.resolve (.call .undefined [v])
  | .throw e => invoke cap.reject (.call .undefined [e])
  | .breakLoop .. | .continueLoop .. => required none

structure GeneratorFrame where
  context : ExecutionContext
  resume : Outcome Value → Program Completion

/-- Only finitely many environment identities are in use: every identity from
some bound on is unused. Every heap a program starts from or reaches has this
property (NewDeclarativeEnvironment and its siblings take one unused identity
at a time), so `newEnv` always has an identity to take. -/
def EnvsBounded (envs : EnvId → Option Environment) : Prop :=
  ∃ N, ∀ i : EnvId, N ≤ i.id → envs i = none

theorem EnvsBounded.empty : EnvsBounded fun _ => none := ⟨0, fun _ _ => rfl⟩

theorem EnvsBounded.update {envs : EnvId → Option Environment} (bounded : EnvsBounded envs)
    (eid : EnvId) (e : Environment) :
    EnvsBounded fun i => if i = eid then some e else envs i := by
  obtain ⟨N, free⟩ := bounded
  refine ⟨max N (eid.id + 1), fun i le => ?_⟩
  have ne : i ≠ eid := by rintro rfl; omega
  simp only [ne, ite_false]
  exact free i (by omega)

structure Heap where
  /-- The for-in guards of started enumerations, most recent first. A finite
  list lets every write decide each guard at once. Nothing is kept for later,
  so a write never retains an earlier version of any object. -/
  guards : List (ObjectId × Enumeration.Guard) := []
  realms : Nat → Option Realm := fun _ => none
  nextPrivateName : Nat := 0
  generators : ObjectId → Option GeneratorFrame := fun _ => none
  generatorAwaits : Nat → Option ObjectId := fun _ => none
  escapedPatterns : JSString → JSString → Option JSString := fun _ _ => none
  dynamicRootCount : Nat := 0
  templates : Nat → TemplateSite → Option ObjectId := fun _ _ => none
  nextSuspension : Nat := 0
  suspensions : Nat → Option AsyncSuspension := fun _ => none
  promiseRecords : RecordId → Option PromiseRecord := fun _ => none
  promiseJobs : List ScheduledPromiseJob := []
  rejectionEvents : List (ObjectId × Bool) := []
  keptAlive : List Value := []
  cleanupJobs : List ObjectId := []
  cleanupErrors : List Value := []
  memoryEvents : List MemoryEntry := []
  growthCalls : List GrowthCall := []
  detachments : ObjectId → Nat := fun _ => 0
  waiters : Memory.Waiters.State := {}
  waitCount : Nat := 0
  waitTimeouts : List ScheduledWaitTimeout := []
  sharedBlocks : Nat → Option Nat := fun _ => none
  spinSignals : Nat := 0
  timeReads : Nat := 0
  lastUTC : Date.Time := ⟨0,by decide⟩
  nativeTexts : ObjectId → Option JSString := fun _ => none
  randomCounts : Nat → Nat := fun _ => 0
  symbolAllocated : SymbolId → Bool := fun _ => false
  registry : List RegistryEntry := []
  wellKnown : List RegistryEntry := []
  contexts : ContextStack := []
  symbolDescriptions : SymbolId → Option JSString := fun _ => none
  objects : ObjectId → Option Cell
  modules : ModuleId → Option ModuleRecord := fun _ => none
  moduleOrder : Nat := 0
  loadingStates : Nat → Option GraphLoadingState := fun _ => none
  dynamicRequests : List DynamicLoadRequest := []
  /-- Realm and Script record histories. Module histories reside on the Module Record. -/
  scripts : Nat → Option ScriptRecord := fun _ => none
  importHistory : ImportReferrer → ImportHistory := fun _ => {}
  loadRequests : List LoadRequest := []
  /-- Append-only histories in reverse issue order. A deferred host
  request keeps its original payload here even after completion. -/
  issuedGraph : List LoadRequest := []
  issuedDynamic : List DynamicLoadRequest := []
  envs : EnvId → Option Environment
  /-- Only finitely many environment identities are in use (`EnvsBounded`). -/
  envsBounded : EnvsBounded envs := by
    first | exact EnvsBounded.empty | exact EnvsBounded.empty.update _ _

/-- Every heap has unused environment identities beyond any bound. -/
theorem Heap.envs_unused (h : Heap) (bound : Nat) : ∃ i : EnvId, bound ≤ i.id ∧ h.envs i = none := by
  obtain ⟨N, free⟩ := h.envsBounded
  exact ⟨⟨max N bound⟩, Nat.le_max_right _ _, free _ (Nat.le_max_left _ _)⟩

/-- Every heap has an unused environment identity. -/
theorem Heap.envs_free (h : Heap) : ∃ i : EnvId, h.envs i = none :=
  let ⟨i, _, free⟩ := h.envs_unused 0; ⟨i, free⟩

def Heap.enqueueGraph (h : Heap) (req : LoadRequest) : Heap :=
  {h with loadRequests := h.loadRequests ++ [req], issuedGraph := req :: h.issuedGraph}

def Heap.enqueueDynamic (h : Heap) (req : DynamicLoadRequest) : Heap :=
  {h with dynamicRequests := h.dynamicRequests ++ [req], issuedDynamic := req :: h.issuedDynamic}

def Heap.storeFrame (h : Heap) (g : ObjectId) (frame : Option GeneratorFrame) : Heap :=
  {h with generators := fun id => if id = g then frame else h.generators id}

def Heap.beginGenerator (h : Heap) (g : ObjectId) (ctx : ExecutionContext) : Heap :=
  {h.storeFrame g none with contexts := ctx :: h.contexts}

def Heap.pauseGenerator (h : Heap) (g : ObjectId) (stack : ContextStack)
    (frame : GeneratorFrame) (point : SuspensionPoint) : Heap :=
  let saved := {h.storeFrame g (some frame) with contexts := stack}
  match point with
  | .yielding _ => saved
  | .awaitAt i => {saved with generatorAwaits := fun j => if j = i then some g else saved.generatorAwaits j}

/-- #sec-getgeneratorkind. A live generator need not use the source
generator representation (for example, an Iterator Helper). The test
is presence of [[AsyncGeneratorState]], including prior to initialization. -/
def Heap.generatorKind (h : Heap) : Option Bool := do
  let g ← (← h.contexts.head?).generator
  let c ← h.objects g
  return c.generatorSlots.any (·.asynchronous) || c.undefinedSlots.contains "AsyncGeneratorState"

def Heap.moduleEnv (h : Heap) (m : ModuleId) := (h.modules m).bind ModuleRecord.environment
def Heap.moduleGraph (h : Heap) : ModuleGraph := fun m => (h.modules m).map ModuleRecord.view
def Heap.setModule (h : Heap) (m : ModuleId) (x : ModuleRecord) : Heap :=
  {h with modules := fun i => if i = m then some x else h.modules i}
def Heap.setLoadingState (h : Heap) (id : Nat) (x : GraphLoadingState) : Heap :=
  {h with loadingStates := fun i => if i = id then some x else h.loadingStates i}

def Heap.freshSymbol (h : Heap) (s : SymbolId) : Prop :=
  h.symbolAllocated s = false ∧ h.symbolDescriptions s = none

def Heap.addSymbol (h : Heap) (s : SymbolId) (desc : Option JSString) : Heap :=
  {h with symbolAllocated := fun i => i == s || h.symbolAllocated i,
          symbolDescriptions := fun i => if i = s then desc else h.symbolDescriptions i}

def Heap.guardOf : List (ObjectId × Enumeration.Guard) → ObjectId → Option Enumeration.Guard
  | [], _ => none
  | (j,g) :: rest, i => if i = j then some g else Heap.guardOf rest i

/-- The for-in guard of an iterator, if its enumeration has started. -/
def Heap.enumerations (h : Heap) (i : ObjectId) : Option Enumeration.Guard := Heap.guardOf h.guards i

theorem Heap.guardOf_map (f : Enumeration.Guard → Enumeration.Guard)
    (l : List (ObjectId × Enumeration.Guard)) (i : ObjectId) :
    Heap.guardOf (l.map fun p => (p.1, f p.2)) i = (Heap.guardOf l i).map f := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j,g⟩ := p
    simp only [List.map,Heap.guardOf]
    split <;> simp [ih]

/-- A guard update that changes no guard leaves the list unchanged. -/
theorem Heap.guards_map_id {f : Enumeration.Guard → Enumeration.Guard} (same : ∀ g, f g = g)
    (l : List (ObjectId × Enumeration.Guard)) : l.map (fun p => (p.1, f p.2)) = l := by
  induction l with
  | nil => rfl
  | cons p rest => simp [same]

/-- Decide every started for-in guard for a write of `new` over `old`.
Irreducible: reducing a heap to a structure literal must not unfold the
whole chain of earlier writes. Use the lemmas below for its value. -/
@[irreducible] def Heap.writeGuards (o : ObjectId) (old : Option Cell) (new : Ordinary)
    (gs : List (ObjectId × Enumeration.Guard)) : List (ObjectId × Enumeration.Guard) :=
  gs.map fun p => (p.1,
    match old with
    | some prev => p.2.write o prev.base new
    | none => p.2)

theorem Heap.writeGuards_none (o : ObjectId) (new : Ordinary) (gs : List (ObjectId × Enumeration.Guard)) :
    Heap.writeGuards o none new gs = gs := by
  unfold Heap.writeGuards
  exact Heap.guards_map_id (f := fun g => g) (fun _ => rfl) gs

theorem Heap.writeGuards_unchanged (o : ObjectId) (old : Cell) (new : Ordinary)
    (gs : List (ObjectId × Enumeration.Guard))
    (same : ∀ g : Enumeration.Guard, g.write o old.base new = g) :
    Heap.writeGuards o (some old) new gs = gs := by
  unfold Heap.writeGuards
  exact Heap.guards_map_id (f := fun g => g.write o old.base new) same gs

def Heap.set (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  { h with
    objects := fun j => if j = o then some c else h.objects j
    detachments := fun i =>
      if i = o && ((h.objects i).bind Cell.buffer).any (fun b => !b.detached) &&
          !(c.buffer.any (fun b => !b.detached)) then h.detachments i + 1 else h.detachments i
    guards := Heap.writeGuards o (h.objects o) c.base h.guards }

/-- Writing an object commutes with replacing the context stack. -/
theorem Heap.set_withContexts (h : Heap) (cs : List ExecutionContext) (o : ObjectId) (c : Cell) :
    ({h with contexts := cs} : Heap).set o c = {h.set o c with contexts := cs} := rfl

/-- A write updates every started guard against the old and new views. -/
@[simp] theorem Heap.enumerations_set (h : Heap) (o : ObjectId) (c : Cell) (i : ObjectId) :
    (h.set o c).enumerations i = (h.enumerations i).map fun g =>
      match h.objects o with
      | some old => g.write o old.base c.base
      | none => g := by
  unfold Heap.set Heap.enumerations Heap.writeGuards
  exact Heap.guardOf_map (fun g => match h.objects o with
    | some old => g.write o old.base c.base
    | none => g) h.guards i

theorem Heap.get_set (h : Heap) (o : ObjectId) (c : Cell) : (h.set o c).objects o = some c :=
  by simp [Heap.set]
theorem Heap.get_other (h : Heap) (o j : ObjectId) (c : Cell) (ne : j ≠ o) :
    (h.set o c).objects j = h.objects j := by simp [Heap.set, ne]

/-- A browser host can reject private elements on its own exotic objects.
For each identity the completion kind must be stable across calls. -/
structure Host where
  resizeBuffer : ObjectId → Nat → Program Bool := fun _ _ => pure false
  growBuffer : ObjectId → Nat → Program Bool := fun _ _ => pure false
  makeJobCallback : ObjectId → Program (Option Nat) := fun _ => pure none
  enterJobCallback : JobCallback → Value → List Value → Program (Option Nat) :=
    fun _ _ _ => pure none
  leaveJobCallback : JobCallback → Value → List Value → Option Nat → Outcome Value → Program Unit :=
    fun _ _ _ _ _ => pure ()
  agent : AgentSettings := {}
  agentSignifier : Nat := 0
  agentCanSuspend : Bool := true
  isolatedWaiters : Bool := false
  waitPadding : Nat → Memory.Waiters.Time := fun _ => .zero
  importAttributes : Grammar.ImportAttributeHost := {}
  /-- The hook receives no payload. None defers a mandatory completion to the host queue. -/
  loadImportedModule : ImportReferrer → Grammar.ModuleRequest → Option Nat →
    Program (Option ModuleCompletion) := fun _ _ _ => pure none
  getImportMetaProperties : ModuleId → Program (List (Key × Value)) := fun _ => pure []
  finalizeImportMeta : ObjectId → ModuleId → Program Unit := fun _ _ => pure ()
  syntheticSteps : Nat → ModuleId → Option (Program Unit) := fun _ _ => none
  spinWaitSignal : Bool := false
  canAllocate : Heap → Nat → Bool → Bool := fun _ _ _ => true
  clock : Option (Nat → Date.Time) := none
  /-- A separate simulated host may sample any nondecreasing stream
  from the epoch. An explicit clock takes precedence. -/
  virtualClock : Bool := false
  sourceAvailable : ObjectId → Bool := fun _ => true
  codeForEval : Heap → ObjectId → Option JSString := fun _ _ => none
  debugAction : Program Completion := pure (.normal none)
  ensureCompile : Compilation → Program Unit := fun _ => pure ()
  random : Option (Math.RandomStreams Nat) := none
  ensure : ObjectId → Program Unit := fun _ => pure ()
  allows : ObjectId → Bool := fun _ => true
  /-- Which host exotic objects use OrdinaryGetPrototypeOf. This is
  algorithm identity, not a comparison of the results of two calls.
  OrdinarySetPrototypeOf only follows [[Prototype]] through these objects. -/
  ordinaryGetPrototypeOf : ObjectId → Bool := fun _ => false
  methods : {α : Type} → ContextStack → ObjectId → Cell → Method α → Option (Program α) :=
    fun _ _ _ _ => none

/-- Host hooks can finish normally or throw. A deferred native error
is a throw, while a return injected by generator resumption cannot
serve as the completion of a host hook. -/
def Host.normalOrThrow {α : Type} : Outcome α → Bool
  | .ok _ | .error (.thrown _) | .error (.fault _) => true
  | .error (.returned _) => false

/-- A choice of implementation. History is most recent first. No bound on its
size is prescribed, and each comparison may influence what comes next. -/
structure Sort.Policy where
  next : ObjectId → (items : List Value) → Heap → List (Sort.Event items.length) → Sort.Decision items.length

structure Dispatch where
  sortPolicy : Option Sort.Policy := none
  eval : Realm → Value → Bool → Option (Program Value) := fun _ _ _ => none
  host : Host := {}
  body : {α : Type} → ContextStack → ObjectId → Cell → Method α → Option (Program α)

  /-- Empty on ordinary executions. The hypothetical execution in
  § Liveness must mask WeakRefDeref even inside nested computations. -/
  maskedTarget : Value → Bool := fun _ => false

def Dispatch.derefHeap (δ : Dispatch) (h : Heap) (v : Value) : Heap :=
  {h with keptAlive := if δ.maskedTarget v then h.keptAlive else h.keptAlive ++ [v]}

def Dispatch.derefResult (δ : Dispatch) (v : Value) : Value :=
  if δ.maskedTarget v then .undefined else v

namespace BufferHook

def slots (h : Heap) (obj : ObjectId) : Option BufferSlots := (h.objects obj).bind Cell.buffer

def completion : Outcome Bool → Prop
  | .error (.returned _) => False
  | _ => True

/-- The no-detachment requirement applies to all completions and also
rules out detaching and then replacing the block inside a host call. -/
structure Resize (obj : ObjectId) (length : Nat) (h h' : Heap) (out : Outcome Bool) : Prop where
  allowed : completion out
  unchanged : h'.detachments obj = h.detachments obj
  attached : ∃ b, slots h' obj = some b ∧ b.detached = false ∧
    (out = .ok true → b.byteLength = length)

/-- The host is free to choose when to observe the current length. The
joint memory execution checks that observation and excludes lost growth. -/
inductive Grow (little : Bool) (obj : ObjectId) (length : Nat) (h next : Heap) :
    Outcome Bool → Heap → Prop where
  | fallback : Grow little obj length h next (.ok false) next
  | rangeError : Grow little obj length h next (.error (.fault .rangeError)) next
  | observed (slot : slots h obj = some b) (data : b.byteLengthBlock = some (.shared block 8))
      (cap : b.maxByteLength = some maximum) (fits : length ≤ maximum)
      (kind : out = .ok true ∨ ∃ err, out = .error err ∧ completion out)
      (update : match index with
        | none => out ≠ .ok true
        | some i => out = .ok true ∧ h.memoryEvents.length ≤ i ∧ ∃ m,
            next.memoryEvents[i]? = some m ∧ GrowthCall.installs block (encodeLength length little) m) :
      Grow little obj length h next out
        {next with growthCalls := ⟨block,length,h.memoryEvents.length,next.memoryEvents.length,index⟩ ::
          next.growthCalls}

end BufferHook

/- Small-step expansion of an invocation yields another program. A missing
method body gives no evaluation rule. It cannot produce an arbitrary value. -/
mutual
inductive Runs (δ : Dispatch) : {α : Type} → Heap → Program α → Heap → Outcome α → Prop
  | saveGenerator (fresh : h.generators g = none)
      (tail : Runs δ (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) h' result) :
      Runs δ h (.saveGenerator g ctx task k) h' result
  | startAsync (start : AsyncRun δ h ctx cap task h')
      (tail : Runs δ h' (k (.ok ())) h'' result) :
      Runs δ h (.startAsync ctx cap task k) h'' result
  | done : Runs δ h (.endWith result) h result
  | step (cmd : Executes δ h op h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Runs δ h (.step op k) h'' result

  | loop (steps : Repeats δ h state body h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Runs δ h (.loop state body k) h'' result

inductive Repeats (δ : Dispatch) :
    {σ β : Type} → Heap → σ → (σ → Program (σ ⊕ β)) → Heap → Outcome β → Prop
  | stop (step : Runs δ h (body s) h' (.ok (.inr result))) :
      Repeats δ h s body h' (.ok result)
  | abrupt (step : Runs δ h (body s) h' (.error err)) :
      Repeats δ h s body h' (.error err)
  | more (step : Runs δ h (body s) h' (.ok (.inl next)))
      (tail : Repeats δ h' next body h'' result) :
      Repeats δ h s body h'' result

/-- Run until the next Await suspends. The continuation gets the reaction's
actual completion, which can be a throw and can itself cause a further Await. -/
inductive Suspends (δ : Dispatch) : {α : Type} → Heap → Program α → Heap → SuspensionPoint →
    (Outcome Value → Program α) → Prop
  | here : Suspends δ h (.step (.suspendAt i) k) h (.awaitAt i) k
  | yielded : Suspends δ h (.step (.yieldValue v) k) h (.yielding v) k
  | saveGenerator (fresh : h.generators g = none)
      (tail : Suspends δ (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) h' i resume) :
      Suspends δ h (.saveGenerator g ctx task k) h' i resume
  | step (cmd : Executes δ h op h' response)
      (tail : Suspends δ h' (k response) h'' i resume) :
      Suspends δ h (.step op k) h'' i resume
  | nested (start : AsyncRun δ h ctx cap task h')
      (tail : Suspends δ h' (k (.ok ())) h'' i resume) :
      Suspends δ h (.startAsync ctx cap task k) h'' i resume
  | afterLoop (steps : Repeats δ h state body h' response)
      (tail : Suspends δ h' (k response) h'' i resume) :
      Suspends δ h (.loop state body k) h'' i resume
  | inLoop (part : Suspends δ h (body state) h' i resume) :
      Suspends δ h (.loop state body k) h' i (fun value => resumeLoop (resume value) body k)
  | nextIteration (part : Runs δ h (body state) h' (.ok (.inl state')))
      (tail : Suspends δ h' (.loop state' body k) h'' i resume) :
      Suspends δ h (.loop state body k) h'' i resume

inductive AsyncRun (δ : Dispatch) :
    Heap → ExecutionContext → PromiseCapability → Program Completion → Heap → Prop
  | finish (run : Runs δ {h with contexts := ctx :: h.contexts} body h' (.ok result))
      (settled : Runs δ {h' with contexts := h.contexts} (asyncSettlement cap result) h'' (.ok value)) :
      AsyncRun δ h ctx cap body h''
  | wait (run : Suspends δ {h with contexts := ctx :: h.contexts} body h' (.awaitAt i) resume)
      (top : h'.contexts = suspended :: h.contexts) (fresh : h'.suspensions i = none) :
      AsyncRun δ h ctx cap body
        {h' with contexts := h.contexts, suspensions := fun j =>
          if j = i then some ⟨suspended,cap,resume⟩ else h'.suspensions j}

inductive Executes (δ : Dispatch) : {α : Type} → Heap → Command α → Heap → Outcome α → Prop
  | makeJobCallback (run : Runs δ h (δ.host.makeJobCallback fn) h' (.ok token)) :
      Executes δ h (.makeJobCallback fn) h' (.ok token)
  | enterJobCallback (run : Runs δ h (δ.host.enterJobCallback cb recv args) h' (.ok saved)) :
      Executes δ h (.enterJobCallback cb recv args) h' (.ok saved)
  | leaveJobCallback (run : Runs δ h (δ.host.leaveJobCallback cb recv args saved out) h' (.ok ())) :
      Executes δ h (.leaveJobCallback cb recv args saved out) h' (.ok ())
  | startEnumeration {guard : Enumeration.Guard} (fresh : h.enumerations iterator = none)
      (chain : Enumeration.Initial (fun i => (h.objects i).map Cell.enumerationView) target guard) :
      Executes δ h (.startEnumeration iterator target)
        {h with guards := (iterator,guard) :: h.guards} (.ok ())
  | enumerationChoice {guard : Enumeration.Guard} (found : h.enumerations iterator = some guard) :
      Executes δ h (.enumerationChoice iterator) h (.ok (guard,policy))
  | newPrivateName : Executes δ h (.newPrivateName description)
      {h with nextPrivateName := h.nextPrivateName + 1} (.ok ⟨h.nextPrivateName,description⟩)
  | generatorKind : Executes δ h .generatorKind h (.ok h.generatorKind)
  | sortNext (chosen : δ.sortPolicy = some policy) :
      Executes δ h (.sortNext obj items history) h (.ok (policy.next obj items h history))
  | discardGenerator : Executes δ h (.discardGenerator g) (h.storeFrame g none) (.ok ())
  | claimGeneratorAwait : Executes δ h (.claimGeneratorAwait i)
      {h with generatorAwaits := fun j => if j = i then none else h.generatorAwaits j}
      (.ok (h.generatorAwaits i))
  | generatorFinish (found : h.generators g = some frame)
      (run : Runs δ (h.beginGenerator g frame.context) (frame.resume input) h' (.ok result)) :
      Executes δ h (.driveGenerator g input) {h' with contexts := h.contexts} (.ok (.finish result))
  | generatorPause (found : h.generators g = some frame)
      (run : Suspends δ (h.beginGenerator g frame.context) (frame.resume input) h' point resume)
      (stack : h'.contexts = ctx :: h.contexts) :
      Executes δ h (.driveGenerator g input)
        (h'.pauseGenerator g h.contexts ⟨ctx,resume⟩ point) (.ok (.paused point))
  | escapePattern (ok : RegExp.EscapePattern slots escaped)
      (stable : ∀ prior, h.escapedPatterns slots.source slots.flags = some prior → prior = escaped) :
      Executes δ h (.escapePattern slots)
        {h with escapedPatterns := fun source flags =>
          if source = slots.source ∧ flags = slots.flags then some escaped
          else h.escapedPatterns source flags} (.ok escaped)
  | validLiteral (ok : RegExp.isValidRegularExpressionLiteral annexB literal) :
      Executes δ h (.literalValid annexB literal) h (.ok true)
  | invalidLiteral (bad : RegExp.literalEarlyError annexB literal) :
      Executes δ h (.literalValid annexB literal) h (.ok false)
  | parsePattern (parsed : RegExp.ParsePattern annexB
      (RegExp.text s (RegExp.hasEitherUnicodeFlag (RegExp.modeOf flags)))
      (flags.val.contains 117) (flags.val.contains 118) tree) :
      Executes δ h (.parsePattern annexB s flags) h (.ok tree)
  | matchPattern (matched : RegExp.matchAt slots s index = some result) :
      Executes δ h (.matchPattern slots s index) h (.ok result)
  | newTemplateRoot : Executes δ h .newTemplateRoot
      {h with dynamicRootCount := h.dynamicRootCount + 1} (.ok (2*h.dynamicRootCount+1))
  | templateObject : Executes δ h (.templateObject realm site) h (.ok (h.templates realm.identity site))
  | cacheTemplate (fresh : h.templates realm.identity site = none) :
      Executes δ h (.cacheTemplate realm site obj)
        {h with templates := fun i s =>
          if i = realm.identity ∧ s = site then some obj else h.templates i s} (.ok ())
  | reserveSuspension : Executes δ h .reserveSuspension
      {h with nextSuspension := h.nextSuspension+1} (.ok h.nextSuspension)
  | resumeAsync (found : h.suspensions i = some s)
      (run : AsyncRun δ {h with suspensions := fun j => if j = i then none else h.suspensions j}
        s.context s.capability (s.resume response) h') :
      Executes δ h (.resumeAsync i response) h' (.ok ())
  | newRecord (fresh : h.promiseRecords recId = none) :
      Executes δ h (.newRecord p)
        {h with promiseRecords := fun i => if i = recId then some p else h.promiseRecords i} (.ok recId)
  | readRecord (found : h.promiseRecords recId = some p) :
      Executes δ h (.readRecord recId) h (.ok p)
  | writeRecord (found : h.promiseRecords recId = some old) :
      Executes δ h (.writeRecord recId p)
        {h with promiseRecords := fun i => if i = recId then some p else h.promiseRecords i} (.ok ())
  | enqueuePromise : Executes δ h (.enqueuePromise job realm)
      {h with promiseJobs := h.promiseJobs ++ [⟨job,realm,getActiveScriptOrModule h.contexts⟩]} (.ok ())
  | trackRejection : Executes δ h (.trackRejection obj handled)
      {h with rejectionEvents := h.rejectionEvents ++ [(obj,handled)]} (.ok ())
  | derefTarget : Executes δ h (.derefTarget v) (δ.derefHeap h v) (.ok (δ.derefResult v))
  | keepAlive : Executes δ h (.keepAlive v) {h with keptAlive := h.keptAlive ++ [v]} (.ok ())
  | clearKept : Executes δ h .clearKept {h with keptAlive := []} (.ok ())
  | chooseCleared (atIndex : cells[i]? = some cell) (empty : cell.target = none) :
      Executes δ h (.chooseCleared cells) h (.ok (some i))
  | stopCleanup : Executes δ h (.chooseCleared cells) h (.ok none)
  | cleanupError : Executes δ h (.cleanupError v)
      {h with cleanupErrors := h.cleanupErrors ++ [v]} (.ok ())
  | agent : Executes δ h .agent h (.ok δ.host.agent)
  | agentSignifier : Executes δ h .agentSignifier h (.ok δ.host.agentSignifier)
  | agentCanSuspend : Executes δ h .agentCanSuspend h (.ok δ.host.agentCanSuspend)
  | waitPadding : Executes δ h .waitPadding {h with waitCount := h.waitCount + 1}
      (.ok (δ.host.waitPadding h.waitCount))
  | waiter (others : Memory.Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier op h.waiters before)
      (step : Memory.Waiters.Step δ.host.agentSignifier h.memoryEvents.length
        δ.host.agentCanSuspend before op after out emit) :
      Executes δ h (.waiter op)
        {h with waiters := after, memoryEvents :=
          if emit then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents} (.ok out)
  | resumeNotified (resume : Executes δ h (.waiter (.resume k w none)) h' (.ok result)) :
      Executes δ h (.resumeWait k w) h' (.ok result)
  | resumeTimeout (time : Executes δ h .now h₁ (.ok now))
      (resume : Executes δ h₁ (.waiter (.resume k w (some now.val))) h' (.ok result)) :
      Executes δ h (.resumeWait k w) h' (.ok result)
  | enqueueWaitTimeout (finite : Number.isFinite delay = true)
      (nonnegative : Number.lessThan delay .zero = some false) :
      Executes δ h (.enqueueWaitTimeout realm k w delay)
        {h with waitTimeouts := h.waitTimeouts ++ [⟨realm,k,w,delay⟩]} (.ok ())
  | pause : Executes δ h .pause
      { h with spinSignals := h.spinSignals + δ.host.spinWaitSignal.toNat } (.ok ())
  | canAllocate : Executes δ h (.canAllocate size shared) h (.ok (δ.host.canAllocate h size shared))
  | newSharedBlock (fresh : h.sharedBlocks blockId = none) :
      Executes δ h (.newSharedBlock size)
        { h with sharedBlocks := fun i => if i = blockId then some size else h.sharedBlocks i } (.ok blockId)
  | recordWrite (size : bytes.length = r.size) :
      Executes δ h (.recordWrite r order noTear bytes)
        {h with memoryEvents := h.memoryEvents ++ [⟨.write r order noTear bytes, []⟩]} (.ok ())
  | recordRead (size : chosen.length = r.size) :
      Executes δ h (.recordRead r sc noTear)
        {h with memoryEvents := h.memoryEvents ++ [⟨.read r sc noTear, chosen⟩]} (.ok chosen)
  | compareExchange (size : chosen.length = r.size) (a : expected.length = r.size)
      (b : replacement.length = r.size) :
      Executes δ h (.compareExchange r expected replacement)
        {h with memoryEvents := h.memoryEvents ++
          [⟨if chosen = expected then .rmw r replacement (fun _ ys => ys)
              else .read r true true, chosen⟩]} (.ok chosen)
  | recordRMW (size : chosen.length = r.size) (payload : bytes.length = r.size) :
      Executes δ h (.recordRMW r bytes op)
        {h with memoryEvents := h.memoryEvents ++ [⟨.rmw r bytes op, chosen⟩]} (.ok chosen)
  | contexts : Executes δ h .contexts h (.ok h.contexts)
  | replaceContexts : Executes δ h (.replaceContexts stack) { h with contexts := stack } (.ok ())
  | replaceTop : Executes δ h (.replaceTop ctx) { h with contexts := ctx :: h.contexts.tail } (.ok ())
  | virtualNow (simulation : δ.host.virtualClock = true) (noStream : δ.host.clock = none)
      (later : h.lastUTC.val ≤ t.val) :
      Executes δ h .now {h with timeReads := h.timeReads + 1, lastUTC := t} (.ok t)
  | now (provided : δ.host.clock = some clock) :
      Executes δ h .now {h with timeReads := h.timeReads + 1} (.ok (clock h.timeReads))
  | sourceAvailable : Executes δ h (.sourceAvailable fn) h (.ok (δ.host.sourceAvailable fn))
  | nativeText (valid : Grammar.NativeRepresentation name s)
      (stable : ∀ prior, h.nativeTexts fn = some prior → prior = s) :
      Executes δ h (.nativeText fn name)
        {h with nativeTexts := fun i => if i = fn then some s else h.nativeTexts i} (.ok s)
  | codeForEval : Executes δ h (.codeForEval o) h (.ok (δ.host.codeForEval h o))
  | debugAction (run : Runs δ h δ.host.debugAction h' (.ok out)) :
      Executes δ h .debugAction h' (.ok out)
  | ensureCompile (run : Runs δ h (δ.host.ensureCompile request) h' result)
      (valid : Host.normalOrThrow result = true) :
      Executes δ h (.ensureCompile request) h' result
  | parse (p : Grammar.ASI.RefinedText cfg goal args source tree) :
      Executes δ h (.parse cfg goal args source) h (.ok (some tree))
  | supplementalRejected (bad : Grammar.SupplementalFailure cfg goal args source) :
      Executes δ h (.parse cfg goal args source) h (.ok none)
  | parseFailure (bad : Grammar.ParseFailure cfg goal args source) :
      Executes δ h (.parse cfg goal args source) h (.ok none)
  | rejected (bad : Grammar.cannotParse cfg goal args source) :
      Executes δ h (.parse cfg goal args source) h (.ok none)
  | directEval (defined : δ.eval r v strict = some body) (run : Runs δ h body h' result) :
      Executes δ h (.directEval r v strict) h' result
  | random (provided : δ.host.random = some source) :
      Executes δ h (.random realm)
        {h with randomCounts := fun i => if i = realm then h.randomCounts i + 1 else h.randomCounts i}
        (.ok (source.stream realm (h.randomCounts realm)))
  | newSymbol (fresh : h.freshSymbol s) :
      Executes δ h (.newSymbol desc) (h.addSymbol s desc) (.ok s)
  | registry : Executes δ h .registry h (.ok h.registry)
  | register (fresh : h.freshSymbol s)
      (absent : h.registry.find? (fun e => e.key == k) = none) :
      Executes δ h (.register k)
        {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]} (.ok s)
  | wellKnownNew (fresh : h.freshSymbol entry.symbol)
      (unbound : ∀ e ∈ h.wellKnown, e.key ≠ entry.key) :
      Executes δ h (.wellKnown entry)
        {h.addSymbol entry.symbol (some entry.key) with wellKnown := entry :: h.wellKnown} (.ok ())
  | wellKnownShared (present : entry ∈ h.wellKnown) :
      Executes δ h (.wellKnown entry) h (.ok ())
  | description : Executes δ h (.description symbolId) h (.ok (h.symbolDescriptions symbolId))
  | read (existsCell : h.objects o = some c) :
      Executes δ h (.read o) h (.ok c)
  | readArray (existsCell : h.objects o = some c) (length : arrayLength c n w) :
      Executes δ h (.readArray o) h (.ok (c,n,w))
  | write (existsCell : h.objects o = some old) :
      Executes δ h (.write o c) (h.set o c) (.ok ())
  | registerRealm (fresh : h.realms r.identity = none) (owner : r.agentSignifier = δ.host.agentSignifier) :
      Executes δ h (.registerRealm r)
        { h with
          realms := fun i => if i = r.identity then some r else h.realms i
          templates := fun i s => if i = r.identity then none else h.templates i s
          importHistory := fun ref => if ref = .realm r.identity then {} else h.importHistory ref
          randomCounts := fun i => if i = r.identity then 0 else h.randomCounts i } (.ok ())
  | intrinsic (fresh : h.objects o = none) :
      Executes δ h (.newIntrinsic o c) (h.set o c) (.ok ())
  | alloc (fresh : h.objects o = none) :
      Executes δ h (.newObject c) (h.set o c) (.ok o)
  | resolve : Executes δ h (.resolve (some x)) h (.ok x)
  | resizeBuffer (run : Runs δ h (δ.host.resizeBuffer o n) h' out)
      (allowed : BufferHook.Resize o n h h' out) :
      Executes δ h (.resizeBuffer o n) h' out
  | growBuffer (run : Runs δ h (δ.host.growBuffer o n) next out)
      (allowed : BufferHook.Grow δ.host.agent.littleEndian o n h next out h') :
      Executes δ h (.growBuffer o n) h' out
  | hostEnsure (run : Runs δ h (δ.host.ensure o) h' result)
      (consistent : result.isOk = δ.host.allows o) (valid : Host.normalOrThrow result = true) :
      Executes δ h (.hostEnsure o) h' result
  | newModule (fresh : h.modules m = none) :
      Executes δ h (.newModule x) (h.setModule m x) (.ok m)
  | readModule (found : h.modules m = some x) : Executes δ h (.readModule m) h (.ok x)
  | writeModule (found : h.modules m = some old) :
      Executes δ h (.writeModule m x) (h.setModule m x) (.ok ())
  | incrementModuleOrder : Executes δ h .incrementModuleOrder
      {h with moduleOrder := h.moduleOrder + 1} (.ok h.moduleOrder)
  | resolveExport (resolved : Resolves h.moduleGraph m name result) :
      Executes δ h (.resolveExport m name) h (.ok result)
  | exportedNames (names : ExportedNames h.moduleGraph m result) :
      Executes δ h (.exportedNames m) h (.ok result)
  | moduleNamespace (found : h.modules m = some x)
      (ready : x.cyclic = true → x.status ≠ .new ∧ x.status ≠ .unlinked) :
      Executes δ h (.moduleNamespace m) h (.ok x.namespaceObject)
  | cacheNamespace (found : h.modules m = some x) (fresh : x.namespaceObject = none) :
      Executes δ h (.cacheNamespace m obj) (h.setModule m {x with namespaceObject := some obj}) (.ok ())
  | newLoadingState (fresh : h.loadingStates i = none) :
      Executes δ h (.newLoadingState x) (h.setLoadingState i x) (.ok i)
  | readLoadingState (found : h.loadingStates i = some x) :
      Executes δ h (.readLoadingState i) h (.ok x)
  | writeLoadingState (found : h.loadingStates i = some old) :
      Executes δ h (.writeLoadingState i x) (h.setLoadingState i x) (.ok ())
  | requestModule : Executes δ h (.requestModule req)
      (h.enqueueGraph req) (.ok ())
  | takeRequest (found : h.loadRequests[i]? = some req) :
      Executes δ h (.takeRequest i) {h with loadRequests := h.loadRequests.eraseIdx i} (.ok req)
  | requestDynamic : Executes δ h (.requestDynamic req)
      (h.enqueueDynamic req) (.ok ())
  | takeDynamicRequest (found : h.dynamicRequests[i]? = some req) :
      Executes δ h (.takeDynamicRequest i) {h with dynamicRequests := h.dynamicRequests.eraseIdx i}
        (.ok req)
  | newScript {id : Nat} (fresh : h.scripts id = none) :
      Executes δ h (.newScript record)
        {h with
          scripts := fun i => if i = id then some record else h.scripts i
          importHistory := fun ref => if ref = .script id then {} else h.importHistory ref}
        (.ok id)
  | readScript {id : Nat} (present : h.scripts id = some record) :
      Executes δ h (.readScript id) h (.ok record)
  | readImportHistory : Executes δ h (.readImportHistory ref) h (.ok (h.importHistory ref))
  | writeImportHistory : Executes δ h (.writeImportHistory ref history)
      {h with importHistory := fun key => if key = ref then history else h.importHistory key} (.ok ())
  | hostLoadImportedModule (run : Runs δ h (δ.host.loadImportedModule ref req hostDefined)
      h' (.ok answer)) :
      Executes δ h (.hostLoadImportedModule ref req hostDefined) h' (.ok answer)
  | getImportMetaProperties (run : Runs δ h (δ.host.getImportMetaProperties m) h' (.ok pairs)) :
      Executes δ h (.getImportMetaProperties m) h' (.ok pairs)
  | finalizeImportMeta (run : Runs δ h (δ.host.finalizeImportMeta obj m) h' (.ok ())) :
      Executes δ h (.finalizeImportMeta obj m) h' (.ok ())
  | supportedAttributes : Executes δ h .supportedAttributes h
      (.ok (Grammar.hostGetSupportedImportAttributes δ.host.importAttributes))
  | syntheticSteps (found : δ.host.syntheticSteps steps m = some p) (run : Runs δ h p h' result) :
      Executes δ h (.syntheticSteps steps m) h' result
  | moduleEnv : Executes δ h (.moduleEnv mid) h (.ok (h.moduleEnv mid))
  | newGlobalEnv (fresh : h.envs eid = none) :
      Executes δ h (.newGlobalEnv eid g)
        {h with envs := fun i => if i = eid then some (.global g) else h.envs i,
                envsBounded := h.envsBounded.update eid (.global g)} (.ok ())
  | newEnv (fresh : h.envs eid = none) :
      Executes δ h (.newEnv e) { h with envs := fun i => if i = eid then some e else h.envs i,
                                         envsBounded := h.envsBounded.update eid e }
        (.ok eid)
  | readEnv (existsEnv : h.envs eid = some e) :
      Executes δ h (.readEnv eid) h (.ok e)
  | writeEnv (existsEnv : h.envs eid = some old) :
      Executes δ h (.writeEnv eid e) { h with envs := fun i => if i = eid then some e else h.envs i,
                                              envsBounded := h.envsBounded.update eid e }
        (.ok ())
  | invoke (existsCell : h.objects o = some c) (method : δ.body h.contexts o c m = some body)
      (run : Runs δ h body h' result) : Executes δ h (.invoke o m) h' result
  | string (valid : us.length < 2^53) : Executes δ h (.string us) h (.ok ⟨us,valid⟩)
  | shortestDecimal {w : Number.Numeral} (repr : w.represents decimal m)
      (minimal : ∀ y : Number.Numeral, y.represents decimal m → w.k ≤ y.k) :
      Executes δ h (.shortestDecimal m) h (.ok ⟨w,repr,minimal⟩)
  | format (repr : Number.ToString n b s) : Executes δ h (.format n b) h (.ok ⟨s,repr⟩)
  | bigText (repr : BigInt.ToString z b s) : Executes δ h (.bigText z b) h (.ok ⟨s,repr⟩)
end

theorem Program.bind_done {α : Type} (p : Program α) : p.bind Program.done = p := by
  induction p with
  | endWith r => cases r <;> rfl
  | _ => simp only [Program.bind, *]

theorem Program.pure_bind {α β : Type} (a : α) (k : α → Program β) :
    Program.bind (pure a) k = k a := rfl

theorem Program.if_bind {α β : Type} (cond : Prop) [Decidable cond] (x y : Program α)
    (k : α → Program β) :
    (if cond then x else y).bind k = if cond then x.bind k else y.bind k := by
  split <;> rfl

theorem Program.done_bind {α β : Type} (v : α) (k : α → Program β) :
    (Program.done v).bind k = k v := rfl

theorem Runs.endWith_iff {δ : Dispatch} {h after : Heap} {α : Type} {x out : Outcome α} :
    Runs δ h (.endWith x) after out ↔ after = h ∧ out = x := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem Runs.not_required {δ : Dispatch} {h after : Heap} {α : Type} {out : Outcome α} :
    ¬ Runs δ h (required none) after out := by
  intro run
  cases run with
  | step cmd _ => cases cmd

theorem Program.capture_bind {α β : Type} (p : Program α) (k : Outcome α → Program β) :
    (p.capture.bind k).capture = p.capture.bind (fun a => (k a).capture) := by
  induction p with
  | endWith => rfl
  | _ => simp only [Program.bind,Program.capture, *]

theorem Repeats.iterate {δ : Dispatch} {h after : Heap} {σ β : Type} {s : σ}
    {body : σ → Program (σ ⊕ β)} {result : Outcome β}
    (motive : Heap → σ → Heap → Outcome β → Prop)
    (stop : ∀ {x y state v}, Runs δ x (body state) y (.ok (.inr v)) →
      motive x state y (.ok v))
    (abrupt : ∀ {x y state e}, Runs δ x (body state) y (.error e) →
      motive x state y (.error e))
    (more : ∀ {x y z state next value}, Runs δ x (body state) y (.ok (.inl next)) →
      motive y next z value → motive x state z value)
    (steps : Repeats δ h s body after result) : motive h s after result := by
  revert motive
  induction steps using Repeats.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True) with
  | stop run _ => exact fun _ stop _ _ => stop run
  | abrupt run _ => exact fun _ _ abrupt _ => abrupt run
  | more run _ _ ih => exact fun motive stop abrupt more => more run (ih motive stop abrupt more)
  | _ => trivial

end Ecma262.Runtime

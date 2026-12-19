module

public import Ecma262.Runtime.StandardObjects.Headings

@[expose] public section

namespace Ecma262.Runtime.StandardObjects

/-- In particular an explicit undefined and a missing argument have
the same parameter value, but presence is separately observable. -/
structure Parameter where
  value : Value
  present : Bool

def parameter (args : List Value) (i : Nat) : Parameter :=
  ⟨argument args i,args[i]?.isSome⟩

theorem absent_argument (args : List Value) (i : Nat) (absent : args.length ≤ i) :
    parameter args i = ⟨.undefined,false⟩ := by
  simp [parameter,argument,List.getElem?_eq_none absent]

theorem extra_arguments (args extra : List Value) (i : Nat) (inBounds : i < args.length) :
    parameter (args ++ extra) i = parameter args i := by
  simp [parameter,argument,List.getElem?_append_left inBounds]

/-- On the default argument convention, the required parameter values
are the same after filling the missing positions with undefined. -/
theorem default_values (args : List Value) (n i : Nat) :
    argument (args ++ List.replicate (n - args.length) .undefined) i = argument args i := by
  by_cases valid : i < args.length
  · exact congrArg Parameter.value (extra_arguments args _ i valid)
  · simp only [argument,List.getElem?_append_right (Nat.le_of_not_gt valid),
      List.getElem?_eq_none (Nat.le_of_not_gt valid),List.getElem?_replicate]
    split <;> rfl

/-- The represented initial built-ins with the async call protocol.
Returning a promise (for instance Promise.resolve) does not by itself
give a function the [[Async]] slot value true. -/
def asynchronous : Builtin → Bool
  | .arrayFromAsync | .disposable true .dispose => true
  | _ => false

def explicitConstructor : Builtin → Bool
  | .defaultClassConstructor => true
  | _ => false

/-- Constructor behavior is dispatched exactly for the built-in
constructors and the default class constructor made by MakeConstructor. -/
theorem construct_table (r : Realm) (fn : ObjectId) (op : Builtin)
    (args : List Value) (nt : ObjectId) :
    (builtinConstruct r fn op args nt).isSome = (op.constructible || explicitConstructor op) := by
  cases op <;> rfl

def metadata (v : Value) (configurable : Bool := true) : Property :=
  ⟨.data v false,false,configurable⟩

/-- A name without a prefix, or with the accessor prefix prescribed by
the description. The legacy choice affects only [[InitialName]]. -/
structure FunctionName where
  raw : JSString
  pre : Option JSString := none

def FunctionName.units (n : FunctionName) : Units :=
  match n.pre with
  | none => n.raw.val
  | some s => s.val ++ [32] ++ n.raw.val

def FunctionName.valid (n : FunctionName) (visible initial : JSString) : Prop :=
  visible.val = n.units ∧ (initial = visible ∨ initial = n.raw)

/-- Runtime representation of the standard initial function shape.
Host-supplied extensions and later user mutations are outside this
snapshot. The thrower is frozen after its creation. -/
def BuiltinFunctionObject (r : Realm) (fn : ObjectId) (c : Cell) (name : FunctionName)
    (n : Nat) (parent : ObjectId) (constructor async : Bool) : Prop :=
  let configurable := decide (fn ≠ r.throwTypeError)
  ∃ code visible initial, c.flavor = .builtin code ∧
    c.realm = some r ∧ c.initialName = some initial ∧ name.valid visible initial ∧
    c.base.prototype = some parent ∧ c.base.extensible = configurable ∧
    c.callable = true ∧ c.constructor = constructor ∧ code.constructible = constructor ∧
    asynchronous code = async ∧
    (Number.ofInt n).isIntegral = true ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt n)) configurable) ∧
    c.base.own (key "name") = some (metadata (.string visible) configurable) ∧
    (constructor = false → c.base.own (key "prototype") = none)

def FunctionAt (r : Realm) (h : Heap) (fn : ObjectId) (name : FunctionName) (n : Nat)
    (parent : ObjectId) (constructor async : Bool) : Prop :=
  ∃ c, h.objects fn = some c ∧ BuiltinFunctionObject r fn c name n parent constructor async

def own (h : Heap) (o : ObjectId) (key : Key) : Option Property :=
  (h.objects o).bind fun c => c.base.own key

def pointsTo (h : Heap) (o : ObjectId) (k : Key) (v : ObjectId) : Prop :=
  ∃ w e c, own h o k = some ⟨.data (.object v) w,e,c⟩

def method (r : Realm) (h : Heap) (target : ObjectId) (property : Key)
    (name : JSString) (len : Nat) : Prop :=
  let async := (target == r.arrayConstructor && property == key "fromAsync") ||
    (target == r.disposableProto true && property == key "disposeAsync")
  ∃ fn, pointsTo h target property fn ∧ FunctionAt r h fn ⟨name,none⟩ len r.functionProto false async

def accessor (r : Realm) (h : Heap) (a : AccessorSpec) : Prop :=
  ∃ getter setter, own h a.owner a.property = some ⟨.accessor (some getter) setter,false,true⟩ ∧
    FunctionAt r h getter ⟨a.raw,some (lit "get")⟩ 0 r.functionProto false false ∧
    setter.isSome = a.setter ∧
    ∀ fn, setter = some fn → FunctionAt r h fn ⟨a.raw,some (lit "set")⟩ 1 r.functionProto false false

def Constructors : List Intrinsic :=
  Intrinsic.constructors ++ [.TypedArray,.AsyncFunction,.GeneratorFunction,.AsyncGeneratorFunction]

def constructorLength : Intrinsic → Nat
  | .Array | .ArrayBuffer | .AsyncFunction | .AsyncGeneratorFunction | .BigInt | .Boolean
  | .DataView | .Error | .EvalError | .FinalizationRegistry | .Function | .GeneratorFunction
  | .Number | .Object | .Promise | .RangeError | .ReferenceError | .SharedArrayBuffer
  | .String | .SyntaxError | .TypeError | .URIError | .WeakRef => 1
  | .AggregateError | .RegExp | .Proxy => 2
  | .BigInt64Array | .BigUint64Array | .Float16Array | .Float32Array | .Float64Array
  | .Int8Array | .Int16Array | .Int32Array | .SuppressedError | .Uint8Array
  | .Uint8ClampedArray | .Uint16Array | .Uint32Array => 3
  | .Date => 7
  | _ => 0

def constructorParent (r : Realm) : Intrinsic → ObjectId
  | .AsyncFunction | .AsyncGeneratorFunction | .GeneratorFunction => r.functionConstructor
  | .AggregateError | .EvalError | .RangeError | .ReferenceError | .SuppressedError
  | .SyntaxError | .TypeError | .URIError => r.errorConstructor .base
  | .BigInt64Array | .BigUint64Array | .Float16Array | .Float32Array | .Float64Array
  | .Int8Array | .Int16Array | .Int32Array | .Uint8Array | .Uint8ClampedArray
  | .Uint16Array | .Uint32Array => r.typedArrayConstructor
  | _ => r.functionProto

/-- The named constructors, their prototype objects, and aliases to
the same identities from prototype.constructor. Proxy deliberately
has no prototype property, and Iterator uses an accessor instead. -/
def prototypePairs (r : Realm) : List (ObjectId × ObjectId) :=
  [(r.objectConstructor,r.objectProto),(r.functionConstructor,r.functionProto),
   (r.asyncFunctionConstructor,r.asyncFunctionProto),(r.booleanConstructor,r.booleanProto),
   (r.symbolConstructor,r.symbolProto),(r.numberConstructor,r.numberProto),
   (r.bigintConstructor,r.bigintProto),(r.stringConstructor,r.stringProto),
   (r.dateConstructor,r.dateProto),(r.regExpConstructor,r.regExpProto),
   (r.arrayConstructor,r.arrayProto),(r.typedArrayConstructor,r.typedArrayProto),
   (r.arrayBufferConstructor,r.arrayBufferProto),(r.sharedArrayBufferConstructor,r.sharedArrayBufferProto),
   (r.dataViewConstructor,r.dataViewProto),(r.mapConstructor,r.mapProto),
   (r.setConstructor,r.setProto),(r.iteratorConstructor,r.iteratorProto),
   (r.promiseConstructor,r.promiseProto)] ++
  (errorKinds.map fun k => (r.errorConstructor k,r.errorProto k)) ++
  (Buffer.Element.all.map fun e => (r.typedConstructor e,r.typedProto e)) ++
  (WeakKind.all.map fun k => (r.weakConstructor k,r.weakProto k)) ++
  ([false,true].flatMap fun mode =>
    [(r.disposableConstructor mode,r.disposableProto mode),
     (r.generatorFunctionConstructor mode,r.generatorFunctionProto mode)])

def parentOf (r : Realm) (o : ObjectId) : Option ObjectId :=
  if o = r.objectProto then none
  else if [r.generatorFunctionProto false,r.generatorFunctionProto true,r.asyncFunctionProto].contains o
    then some r.functionProto
  else if [r.arrayIteratorProto,r.stringIteratorProto,r.mapIteratorProto,r.setIteratorProto,
    r.forInIteratorProto,r.wrapForValidIteratorProto,r.iteratorHelperProto,
    r.regExpStringIteratorProto,r.generatorProto false].contains o then some r.iteratorProto
  else if [r.generatorProto true,r.asyncFromSyncIteratorProto].contains o then some r.asyncIteratorProto
  else if Buffer.Element.all.any (fun e => r.typedProto e == o) then some r.typedArrayProto
  else if o ≠ r.errorProto .base ∧ errorKinds.any (fun k => r.errorProto k == o) then
    some (r.errorProto .base)
  else some r.objectProto

/-- Objects created by CreateIntrinsics, including the fresh objects
reached indirectly through dotted references, prototypes and accessors.
Includes cycles without bounding paths. A later mutation of a public
property does not change which objects were in this initial graph. -/
inductive Initial (r : Realm) (h : Heap) : ObjectId → Prop
  | root (i : Intrinsic) : Initial r h (i.get r)
  | proto (fromObj : Initial r h o) (found : h.objects o = some c)
      (edge : c.base.prototype = some p) : Initial r h p
  | data (fromObj : Initial r h o) (edge : pointsTo h o k v) : Initial r h v
  | getter (fromObj : Initial r h o) (edge : own h o k = some ⟨.accessor (some g) s,e,c⟩) :
      Initial r h g
  | setter (fromObj : Initial r h o) (edge : own h o k = some ⟨.accessor g (some s),e,c⟩) :
      Initial r h s

def Fresh (before : Heap) (r : Realm) (h : Heap) : Prop :=
  ∀ o, Initial r h o → before.objects o = none ∧ (h.objects o).isSome = true

def Separate (r : Realm) (h : Heap) (r' : Realm) (h' : Heap) : Prop :=
  ∀ o, Initial r h o → ¬Initial r' h' o

theorem separate_of_fresh {before h : Heap} {r r' : Realm}
    (existing : ∀ o, Initial r before o → (before.objects o).isSome = true)
    (fresh : Fresh before r' h) : Separate r before r' h := by
  intro o old new
  have live := existing o old
  rw [(fresh o new).1] at live
  contradiction

/-- A descriptor template for the defaults and local exceptions.
The unscopables entries come from CreateDataPropertyOrThrow and are
themselves enumerable, unlike the property pointing to the table. -/
structure Attributes where
  writable : Bool := true
  enumerable : Bool := false
  configurable : Bool := true
  deriving DecidableEq

def Attributes.data (a : Attributes) (v : Value) : Property :=
  ⟨.data v a.writable,a.enumerable,a.configurable⟩

def constant : Attributes := {writable := false,configurable := false}

def readOnly : Attributes := {writable := false}

def dataAttributes (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (k : Key) : Attributes :=
  if own h r.arrayProto (.sym r.unscopablesSymbol) =
      some (readOnly.data (.object o)) then {enumerable := true}
  else if c.callable && (k == key "name" || k == lengthKey) then
    if o == r.throwTypeError then constant else readOnly
  else if k = lengthKey ∧ o = r.arrayProto then {configurable := false}
  else if k = lengthKey ∧ o = r.stringProto then constant
  else if k = key "prototype" then
    if o = r.generatorFunctionProto true ∨ o = r.generatorFunctionProto false then readOnly
    else constant
  else if k == key "constructor" &&
      [r.generatorFunctionProto true,r.generatorFunctionProto false,r.generatorProto true,
       r.generatorProto false,r.asyncFunctionProto].contains o then readOnly
  else if k = key "BYTES_PER_ELEMENT" then constant
  else if o = r.functionProto ∧ k = .sym r.hasInstanceSymbol then constant
  else if k = .sym r.tagSymbol ∨ k = .sym r.options.toPrimitiveSymbol ∨
      k = .sym r.unscopablesSymbol then readOnly
  else if o == r.numberConstructor && numberConstants.any (fun item => k == .str item.1)
       || o == r.mathObject && mathConstants.any (fun item => k == .str item.1)
       || o == r.symbolConstructor && (wellKnownSymbols r).any (fun item => k == .str item.1)
    then constant
  else {}

def Defaults (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) : Prop :=
  c.base.extensible = decide (o ≠ r.throwTypeError) ∧
  ∀ k p, c.base.own k = some p →
    match p.fields with
    | .data value _ => p = (dataAttributes r h o c k).data value
    | .accessor _ _ => p.enumerable = false ∧ p.configurable = true

def prototypeLinks (r : Realm) (h : Heap) (opts : Options) : Prop :=
  own h r.proxyConstructor (key "prototype") = none ∧
  (∀ pair ∈ prototypePairs r, pointsTo h pair.1 (key "prototype") pair.2 ∧
    (pair.1 ≠ r.iteratorConstructor →
      (pair.1 ≠ r.weakConstructor .ref ∨ r.browser = true ∨ opts.weakRefConstructor = true) →
        pointsTo h pair.2 (key "constructor") pair.1)) ∧
  (∀ mode : Bool, pointsTo h (r.generatorFunctionProto mode) (key "prototype") (r.generatorProto mode) ∧
    pointsTo h (r.generatorProto mode) (key "constructor") (r.generatorFunctionProto mode))

def intrinsicFunctions (r : Realm) (h : Heap) : Prop :=
  (∀ i ∈ Constructors, FunctionAt r h (i.get r) ⟨(i.binding r).1,none⟩
    (constructorLength i) (constructorParent r i) true false) ∧
  (∀ i ∈ Intrinsic.functions, FunctionAt r h (i.get r) ⟨(i.binding r).1,none⟩
    (if i = .parseInt then 2 else 1) r.functionProto false false) ∧
  FunctionAt r h r.functionProto ⟨JSString.empty,none⟩ 0 r.objectProto false false ∧
  FunctionAt r h r.throwTypeError ⟨JSString.empty,none⟩ 0 r.functionProto false false ∧
  (∀ k ∈ [key "caller",key "arguments"], own h r.functionProto k =
    some ⟨.accessor (some r.throwTypeError) (some r.throwTypeError),false,true⟩)

/-- Only this alias among the string headings has a different name.
The other aliases with a differently spelled key have no heading of
their own in the standard tables. -/
def methodName (r : Realm) (o : ObjectId) (k : JSString) : JSString :=
  if o = r.setProto ∧ k = lit "keys" then lit "values" else k

def functionProperties (r : Realm) (h : Heap) (opts : Options) : Prop :=
  (∀ entry ∈ methods r ++ additionalMethods r opts,
    ∀ m ∈ entry.2, method r h entry.1 (.str m.1) (methodName r entry.1 m.1) m.2.length) ∧
  (∀ m ∈ symbolMethods r, method r h m.1 (.sym m.2.1) m.2.2.1 m.2.2.2) ∧
  (∀ a ∈ accessors r opts, accessor r h a) ∧
  (∀ pair ∈ aliases r opts, ∃ fn,
    pointsTo h pair.1 pair.2.1 fn ∧ pointsTo h pair.2.2.1 pair.2.2.2 fn) ∧
  pointsTo h r.numberConstructor (key "parseFloat") (r.globalFunction .parseFloat) ∧
  pointsTo h r.numberConstructor (key "parseInt") (r.globalFunction .parseInt) ∧
  pointsTo h r.objectProto toStringKey r.objectToString ∧
  pointsTo h r.arrayProto (key "values") r.arrayValues ∧
  pointsTo h (r.generatorProto false) (key "next") r.generatorNext

def legacyGlobals (r : Realm) (opts : Options) : List (JSString × ObjectId) :=
  (if r.browser || opts.legacy.escape then [(lit "escape",r.globalFunction .escape)] else []) ++
  (if r.browser || opts.legacy.unescape then [(lit "unescape",r.globalFunction .unescape)] else [])

def globalProperties (r : Realm) (h : Heap) (thisValue : ObjectId) (opts : Options) : Prop :=
  let g := r.globalObject
  let normal := Attributes.data {}
  (∃ c, h.objects g = some c ∧ validGlobal c = true) ∧
  h.envs r.globalEnv = some (.global (.create g thisValue)) ∧
  own h g (key "globalThis") = some (normal (.object thisValue)) ∧
  own h g (key "undefined") = some (constant.data .undefined) ∧
  own h g (key "NaN") = some (constant.data (.number .nan)) ∧
  own h g (key "Infinity") = some (constant.data (.number (.inf false))) ∧
  (∀ i ∈ Intrinsic.functions ++ opts.shared.bindings ++ Intrinsic.others, own h g (.str (i.binding r).1) = some (normal (.object (i.get r)))) ∧
  (∀ item ∈ legacyGlobals r opts, own h g (.str item.1) = some (normal (.object item.2)) ∧
    FunctionAt r h item.2 ⟨item.1,none⟩ 1 r.functionProto false false)

/-- Stable internal slots of fully initialized built-ins, including
Proxy.revocable's special closure and default class constructors after
MakeConstructor. Unlike their initial metadata these survive user writes. -/
def BuiltinSlots (r : Realm) (c : Cell) (async : Bool) : Prop :=
  c.realm = some r ∧ c.initialName.isSome = true ∧ c.callable = true ∧
  match c.flavor with
  | .builtin op =>
    async = asynchronous op ∧ c.constructor = (op.constructible || explicitConstructor op)
  | .revoker _ => async = false ∧ c.constructor = false
  | _ => False

/-- The direct definitions have distinct identities. Remove the listed
synonyms before checking, rather than allocating fresh functions at
every occurrence. Accessor pairs count as two functions. -/
def directFunctions (r : Realm) (h : Heap) (opts : Options) : List ObjectId :=
  let ref := fun o k => match own h o k with
    | some ⟨.data (.object fn) _,_,_⟩ => [fn]
    | some ⟨.accessor getter setter,_,_⟩ => getter.toList ++ setter.toList
    | _ => []
  (Constructors ++ Intrinsic.functions).map (Intrinsic.get r) ++
  [r.throwTypeError,r.functionProto] ++ (legacyGlobals r opts).map Prod.snd ++
  ((methods r ++ additionalMethods r opts).flatMap fun (o,ms) => ms.flatMap fun (s,_) =>
    if (o = r.setProto ∧ s = lit "keys") ∨ (o = r.typedArrayProto ∧ s = lit "toString") ∨
      (o = r.numberConstructor ∧ (s = lit "parseFloat" ∨ s = lit "parseInt"))
    then [] else ref o (.str s)) ++
  ((symbolMethods r).flatMap fun (o,s,_,_) => ref o (.sym s)) ++
  ((accessors r opts).flatMap fun a => ref a.owner a.property)

/-- Inspect the initial object graph, before host extensions or script
mutations. The three snapshots are the input to CreateIntrinsics, its
output, and the output of SetDefaultGlobalBindings respectively. -/
structure InitialState (r : Realm) (before intrinsics global : Heap)
    (thisValue : ObjectId) (opts : Options) : Prop where
  intrinsicIds : Intrinsic.WellFormed r intrinsics
  fresh : Fresh before r intrinsics
  legacyFresh : ∀ item ∈ legacyGlobals r opts, before.objects item.2 = none ∧
    FunctionAt r intrinsics item.2 ⟨item.1,none⟩ 1 r.functionProto false false
  functions : intrinsicFunctions r intrinsics
  methods : functionProperties r intrinsics opts
  independent : (directFunctions r intrinsics opts ++
    (prototypePairs r).filterMap (fun pair => if pair.2 = r.functionProto then none else some pair.2) ++
    (Intrinsic.all.filterMap fun i =>
      if i ∈ Constructors ∨ i ∈ Intrinsic.functions ∨ i = .ThrowTypeError then none
      else some (i.get r))).Nodup
  prototypes : prototypeLinks r intrinsics opts
  objectKinds : ∀ o, Initial r intrinsics o → ∀ c, intrinsics.objects o = some c →
    if (directFunctions r intrinsics opts).contains o then
      ∃ async, BuiltinSlots r c async
    else c.callable = false ∧ c.constructor = false
  defaultAttributes : ∀ o, Initial r intrinsics o → ∀ c, intrinsics.objects o = some c →
    Defaults r intrinsics o c
  prototypeDefaults : ∀ o, Initial r intrinsics o → ∀ c, intrinsics.objects o = some c →
    c.callable = false →
    c.base.prototype = if own intrinsics r.arrayProto (.sym r.unscopablesSymbol) =
      some (readOnly.data (.object o)) then none else parentOf r o
  globalBindings : globalProperties r global thisValue opts

section Operational
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {h : Heap} {r : Realm} {o : ObjectId} {c : Cell} {code : Builtin}

/-- Ordinary methods, including [[GetPrototypeOf]] and both descriptor
operations, need no separate dispatch on built-in function objects. -/
def ordinaryMethod : Method α → Bool
  | .call .. | .construct .. => false
  | _ => true

theorem ordinary_dispatch (initial : Realm) (stack : ContextStack) (m : Method α)
    (builtin : c.flavor = .builtin code) (ordinary : ordinaryMethod m = true) :
    (runtimeDispatch initial).body stack o c m = ordinaryBody o c m := by
  cases m <;> first | contradiction | simp only [runtimeDispatch,builtin,builtinBody]

theorem call_in_creation_realm (initial : Realm) (stack : ContextStack)
    (recv : Value) (args : List Value) (builtin : c.flavor = .builtin code)
    (owner : c.realm = some r) :
    (runtimeDispatch initial).body stack o c (.call recv args) =
      some (withContext {realm := r,function := some o}
        (exposeThrow r (builtinCall r o code recv args))) := by
  simp [runtimeDispatch,builtin,builtinBody,owner]

theorem constructor_dispatch (initial : Realm) (stack : ContextStack) (args : List Value)
    (nt : ObjectId) (builtin : c.flavor = .builtin code) (owner : c.realm = some r) :
    ((runtimeDispatch initial).body stack o c (.construct args nt)).isSome =
      (c.constructor && (code.constructible || explicitConstructor code)) := by
  cases enabled : c.constructor <;> simp [runtimeDispatch,builtin,builtinBody,owner,enabled,construct_table]

/-- A function cannot have been initialized for two distinct realms.
This follows from the runtime slot, independently of the object graph. -/
theorem function_owner_unique {a b : Realm} {name name' : FunctionName}
    (one : FunctionAt a h o name n p ctor async)
    (two : FunctionAt b h o name' n' p' ctor' async') : a = b := by
  obtain ⟨c,live,_,_,_,_,owner,_⟩ := one
  obtain ⟨c',live',_,_,_,_,owner',_⟩ := two
  rw [live] at live'
  cases live'
  exact Option.some.inj (owner.symm.trans owner')

/-- Both and only the two async built-ins use the async protocol in
the initial graph. The protocol includes a call to AsyncFunctionStart. -/
theorem asynchronous_call (r : Realm) (fn : ObjectId) (recv : Value) (args : List Value)
    (isAsync : asynchronous code = true) :
    builtinCall r fn code recv args =
      asyncBuiltin r (match code with
        | .arrayFromAsync => arrayFromAsync r recv (argument args 0) (argument args 1) (argument args 2)
        | _ => disposableMethod r true .dispose recv [] (some (await r))) := by
  cases code <;> first | rfl | try contradiction
  case disposable mode op =>
    cases mode <;> cases op <;> first | rfl | contradiction

def builtFunction (r : Realm) (op : Builtin) (parent : ObjectId) (len : Nat)
    (visible initial : JSString) : Cell :=
  let c := builtinCell r op (some parent)
  let base := (c.base.put lengthKey (metadata (.number (.ofInt len)))).put (key "name")
    (metadata (.string visible))
  {c with base,initialName := some initial}

/-- Heap writes of the generic initializer, specialized to a supplied
name. The allocation and the two DefineOwnProperty operations follow
the actual runtime dispatch, even when the caller and owner differ. -/
def initialized (h : Heap) (r : Realm) (o : ObjectId) (op : Builtin) (parent : ObjectId)
    (len : Nat) (visible initial : JSString) : Heap :=
  let c := builtinCell r op (some parent)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt len)))}
  let named := {lengthCell with initialName := some initial}
  (((h.set o c).set o lengthCell).set o named).set o (builtFunction r op parent len visible initial)

theorem create_function (caller r : Realm) (code : Builtin) (parent : ObjectId)
    (name : FunctionName) (visible : JSString) (len : Nat) (legacy : Bool)
    (units : visible.val = name.units) (fresh : h.objects o = none) :
    Runs (runtimeDispatch caller) h
      (createBuiltinFunction r code len (.str name.raw) name.pre (some (some parent)) legacy)
      (initialized h r o code parent len visible (if legacy then name.raw else visible)) (.ok o) := by
  let c := builtinCell r code (some parent)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt len)))}
  let initial := if legacy then name.raw else visible
  let named := {lengthCell with initialName := some initial}
  let result := builtFunction r code parent len visible initial
  let h₁ := h.set o c
  let h₂ := h₁.set o lengthCell
  let h₃ := h₂.set o named
  have start : h₁.objects o = some c := h.get_set _ _
  have afterLength : h₂.objects o = some lengthCell := h₁.get_set _ _
  have afterName : h₃.objects o = some named := h₂.get_set _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke start (body := saveChange o c (true,lengthCell.base))
    rfl (.step (.write start) .done)) ?_
  obtain ⟨raw,pre⟩ := name
  cases pre with
  | none =>
    have eq : visible = raw := Subtype.ext units
    subst visible
    refine .step (.read afterLength) (.step (.write afterLength) ?_)
    exact .step (.invoke afterName (body := saveChange o named (true,result.base))
      rfl (.step (.write afterName) .done)) .done
  | some s =>
    obtain ⟨us,valid⟩ := visible
    change us = s.val ++ [32] ++ raw.val at units
    subst us
    refine .step (.string valid) (.step (.read afterLength) (.step (.write afterLength) ?_))
    exact .step (.invoke afterName (body := saveChange o named (true,result.base))
      rfl (.step (.write afterName) .done)) .done

theorem initialized_function (r : Realm) (code : Builtin) (parent : ObjectId)
    (name : FunctionName) (visible : JSString) (len : Nat) (legacy : Bool)
    (units : visible.val = name.units) (integral : (Number.ofInt len).isIntegral = true)
    (different : o ≠ r.throwTypeError) :
    FunctionAt r (initialized h r o code parent len visible (if legacy then name.raw else visible))
      o name len parent code.constructible (asynchronous code) := by
  refine ⟨_,Heap.get_set _ _ _,code,visible,_,rfl,rfl,rfl,⟨units,?_⟩,rfl,?_,rfl,rfl,rfl,rfl,integral,?_,?_,?_⟩
  · split <;> simp
  · rw [decide_eq_true different]; rfl
  · rw [decide_eq_true different]; rfl
  · rw [decide_eq_true different]; rfl
  · intro; rfl

end Operational
/-- Common metadata of ordinary function instances and bound function
exotics at creation. Bound functions inherit their target's constructor
capability without getting a prototype data property. Bind has its own
positive-infinity case. For generators the prototype is used by Call.
Classes can override properties subsequently by defining static members. -/
def FunctionInstance (h : Heap) (fn : ObjectId) (c : Cell) : Prop :=
  let proto := c.base.own (key "prototype")
  h.objects fn = some c ∧ c.callable = true ∧
  (∃ name, c.base.own (key "name") = some (metadata (.string name))) ∧
  match c.flavor with
  | .bound target _ _ =>
    proto = none ∧
    (∃ t, h.objects target = some t ∧ c.constructor = t.constructor) ∧
    ∃ n, (n = Number.inf false ∨ (n.isIntegral = true ∧ n.intForBits ≥ 0)) ∧
      c.base.own lengthKey = some (metadata (.number n))
  | .function slots =>
    c.realm.isSome = true ∧
    c.base.own lengthKey =
      some (metadata (.number (.ofInt (expectedArgumentCount slots.params)))) ∧
    let gen := slots.code.symbol == some .GeneratorBody || slots.code.symbol == some .AsyncGeneratorBody
    (gen = true → c.constructor = false ∧ slots.classConstructor = false) ∧
    if c.constructor || gen then
      ∃ obj pc, h.objects obj = some pc ∧ pc.flavor = .ordinary ∧
        proto = some ⟨.data (.object obj) (!slots.classConstructor),false,false⟩ ∧
        (gen = true → pc.base.own (key "constructor") = none) ∧
        (gen = false → pc.base.own (key "constructor") =
          some ⟨.data (.object fn) true,false,true⟩)
    else proto = none
  | _ => False

/-- Split the initializer exactly at the two snapshots used above. -/
def prepareGlobal (r : Realm) (hooks : RealmHooks) (continueWith : ObjectId → Program Unit) :=
  hooks.prepare r continueWith

def options (hooks : RealmHooks) (proto accessors date : Bool) : Options :=
  {legacy := hooks.legacyBuiltins,shared := hooks.sharedAccess,
   protoAccessor := proto,getterSetters := accessors,date,weakRefConstructor := hooks.weakRefConstructor}

def core (r : Realm) (opts : Options) :=
  createCoreIntrinsics r (r.browser || opts.protoAccessor) (r.browser || opts.getterSetters)
    opts.date opts.legacy opts.weakRefConstructor

def stages (r : Realm) (hooks : RealmHooks) (proto accessors date : Bool) : Program Unit := do
  core r (options hooks proto accessors date)
  prepareGlobal r hooks fun thisValue => do
    setDefaultGlobalBindings r thisValue hooks.legacyBuiltins hooks.sharedAccess
    HostLayer.checked (hooks.addProperties r)

theorem stages_eq (r : Realm) (hooks : RealmHooks) (proto accessors date : Bool) :
    stages r hooks proto accessors date = initializeHostDefinedRealm r hooks proto accessors date := by
  rfl

/-- A successful realization of the contract records the actual
intermediate heaps. Host extensions run after the final metadata check. -/
structure Initialized (r : Realm) (hooks : RealmHooks) (proto accessors date : Bool)
    (δ : Dispatch) (before intrinsics ready global final : Heap) (thisValue : ObjectId) : Prop where
  create : Runs δ before (core r (options hooks proto accessors date)) intrinsics (.ok ())
  prepare : ∀ (k : ObjectId → Program Unit) last result, Runs δ ready (k thisValue) last result →
    Runs δ intrinsics (prepareGlobal r hooks k) last result
  bindings : Runs δ ready
    (setDefaultGlobalBindings r thisValue hooks.legacyBuiltins hooks.sharedAccess) global (.ok ())
  checked : InitialState r before intrinsics global thisValue (options hooks proto accessors date)
  extensions : Runs δ global (hooks.addProperties r) final (.ok ())

theorem Initialized.run {accessors : Bool}
    (init : Initialized r hooks proto accessors date δ before intrinsics ready global final thisValue) :
    Runs δ before (initializeHostDefinedRealm r hooks proto accessors date) final (.ok ()) := by
  rw [← stages_eq]
  unfold stages
  apply Runs.bind_normal init.create
  apply init.prepare
  exact Runs.bind_normal (k := fun _ => HostLayer.checked (hooks.addProperties r)) init.bindings
    (HostLayer.checked_ok init.extensions)

end Ecma262.Runtime.StandardObjects

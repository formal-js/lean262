module

public import Ecma262.Runtime.HostLayer.Guard
public import Ecma262.Runtime.Intrinsic
public import Ecma262.Runtime.Builtins

@[expose] public section

namespace Ecma262.Runtime

def installFunction (r : Realm) (id : ObjectId) (code : Builtin) (proto : ObjectId)
    (len : Nat) (name : JSString) : Program Unit := do
  Program.issue (.newIntrinsic id (builtinCell r code (some proto)))
  setFunctionLength id (Number.ofInt len)
  setFunctionName id (.inl (.str name))

def installData (target : ObjectId) (k : Key) (v : Value)
    (writable : Bool := true) (configurable : Bool := true) : Program Unit :=
  definePropertyOrThrow target k ⟨.data (some v) (some writable),some false,some configurable⟩

def installMethods (r : Realm) (target : ObjectId)
    (methods : List (JSString × Nat × Builtin)) : Program Unit := do
  for (name,n,code) in methods do
    let f ← createBuiltinFunction r code n (.str name)
    installData target (.str name) (.object f)

def installAccessor (r : Realm) (target : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin := none) : Program Unit := do
  let g ← createBuiltinFunction r getter 0 (.str name) (some (lit "get"))
  let s : Option ObjectId ← match setter with
    | none => pure none
    | some code => some <$> createBuiltinFunction r code 1 (.str name) (some (lit "set"))
  definePropertyOrThrow target k ⟨.accessor (some (some g)) (some s),some false,some true⟩

def installTag (r : Realm) (obj : ObjectId) (s : JSString) :=
  installData obj (.sym r.tagSymbol) (.string s) false true

def installCollectionConstructor (r : Realm) (ctor proto : ObjectId) : Program Unit := do
  installData ctor (key "prototype") (.object proto) false false
  installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  installData proto (key "constructor") (.object ctor)

def installMap (r : Realm) : Program Unit := do
  let p := r.mapProto
  installMethods r r.mapConstructor [(lit "groupBy",2,.mapGroupBy)]
  installCollectionConstructor r r.mapConstructor p
  let entries ← createBuiltinFunction r (.map (.iter .pair)) 0 (key "entries")
  installMethods r p [(lit "clear",0,.map .clear),(lit "delete",1,.map .delete)]
  installData p (key "entries") (.object entries)
  installMethods r p [
    (lit "forEach",1,.map .forEach), (lit "get",1,.map .get),
    (lit "getOrInsert",2,.map .getOrInsert),
    (lit "getOrInsertComputed",2,.map .getOrInsertComputed),
    (lit "has",1,.map .has), (lit "keys",0,.map (.iter .key)), (lit "set",2,.map .set)]
  installAccessor r p (key "size") (lit "size") (.map .size)
  installMethods r p [(lit "values",0,.map (.iter .value))]
  installData p (.sym r.iteratorSymbol) (.object entries)
  installTag r p (lit "Map")
  installMethods r r.mapIteratorProto [(lit "next",0,.mapNext)]
  installTag r r.mapIteratorProto (lit "Map Iterator")

def installSet (r : Realm) : Program Unit := do
  let p := r.setProto
  installCollectionConstructor r r.setConstructor p
  let values ← createBuiltinFunction r (.set (.iter false)) 0 (key "values")
  installMethods r p [
    (lit "add",1,.set .add), (lit "clear",0,.set .clear), (lit "delete",1,.set .delete),
    (lit "difference",1,.set (.combine .difference)), (lit "entries",0,.set (.iter true)),
    (lit "forEach",1,.set .forEach), (lit "has",1,.set .has),
    (lit "intersection",1,.set (.combine .intersection)),
    (lit "isDisjointFrom",1,.set (.combine .disjoint)),
    (lit "isSubsetOf",1,.set (.combine .subset)),
    (lit "isSupersetOf",1,.set (.combine .superset))]
  installData p (key "keys") (.object values)
  installAccessor r p (key "size") (lit "size") (.set .size)
  installMethods r p [(lit "symmetricDifference",1,.set (.combine .symmetricDifference)),
                      (lit "union",1,.set (.combine .union))]
  installData p (key "values") (.object values)
  installData p (.sym r.iteratorSymbol) (.object values)
  installTag r p (lit "Set")
  installMethods r r.setIteratorProto [(lit "next",0,.setNext)]
  installTag r r.setIteratorProto (lit "Set Iterator")

def installReflection (r : Realm) : Program Unit := do
  installMethods r r.reflectObject [
    (lit "apply",3,.reflect .apply), (lit "construct",2,.reflect .construct),
    (lit "defineProperty",3,.reflect .defineProperty),
    (lit "deleteProperty",2,.reflect .deleteProperty), (lit "get",2,.reflect .get),
    (lit "getOwnPropertyDescriptor",2,.reflect .getOwnPropertyDescriptor),
    (lit "getPrototypeOf",1,.reflect .getPrototypeOf), (lit "has",2,.reflect .has),
    (lit "isExtensible",1,.reflect .isExtensible), (lit "ownKeys",1,.reflect .ownKeys),
    (lit "preventExtensions",1,.reflect .preventExtensions), (lit "set",3,.reflect .set),
    (lit "setPrototypeOf",2,.reflect .setPrototypeOf)]
  installTag r r.reflectObject (lit "Reflect")
  installMethods r r.proxyConstructor [(lit "revocable",2,.proxyRevocable)]

def installObject (r : Realm) (legacyProto legacyAccessors : Bool) : Program Unit := do
  let p := r.objectProto
  let ctor := r.objectConstructor
  installData ctor (key "prototype") (.object p) false false
  installMethods r ctor [
    (lit "assign",2,.objectStatic .assign), (lit "create",2,.objectStatic .create),
    (lit "defineProperties",2,.objectStatic .defineProperties),
    (lit "defineProperty",3,.objectStatic .defineProperty),
    (lit "entries",1,.objectStatic .entries), (lit "freeze",1,.objectStatic .freeze),
    (lit "fromEntries",1,.objectStatic .fromEntries),
    (lit "getOwnPropertyDescriptor",2,.objectStatic .getOwnPropertyDescriptor),
    (lit "getOwnPropertyDescriptors",1,.objectStatic .getOwnPropertyDescriptors),
    (lit "getOwnPropertyNames",1,.objectStatic .getOwnPropertyNames),
    (lit "getOwnPropertySymbols",1,.objectStatic .getOwnPropertySymbols),
    (lit "getPrototypeOf",1,.objectStatic .getPrototypeOf),
    (lit "groupBy",2,.objectStatic .groupBy), (lit "hasOwn",2,.objectStatic .hasOwn),
    (lit "is",2,.objectStatic .is), (lit "isExtensible",1,.objectStatic .isExtensible),
    (lit "isFrozen",1,.objectStatic .isFrozen), (lit "isSealed",1,.objectStatic .isSealed),
    (lit "keys",1,.objectStatic .keys), (lit "preventExtensions",1,.objectStatic .preventExtensions),
    (lit "seal",1,.objectStatic .seal), (lit "setPrototypeOf",2,.objectStatic .setPrototypeOf),
    (lit "values",1,.objectStatic .values)]
  installData p (key "constructor") (.object ctor)
  installMethods r p [
    (lit "hasOwnProperty",1,.objectProto .hasOwnProperty),
    (lit "isPrototypeOf",1,.objectProto .isPrototypeOf),
    (lit "propertyIsEnumerable",1,.objectProto .propertyIsEnumerable),
    (lit "toLocaleString",0,.objectProto .toLocaleString)]
  installFunction r r.objectToString (.objectProto .toString) r.functionProto 0 (lit "toString")
  installData p toStringKey (.object r.objectToString)
  installMethods r p [(lit "valueOf",0,.objectProto .valueOf)]
  if legacyProto then
    installAccessor r p (key "__proto__") (lit "__proto__") (.objectProto .getProto)
      (some (.objectProto .setProto))
  if legacyAccessors then
    installMethods r p [
      (lit "__defineGetter__",2,.objectProto .defineGetter),
      (lit "__defineSetter__",2,.objectProto .defineSetter),
      (lit "__lookupGetter__",1,.objectProto .lookupGetter),
      (lit "__lookupSetter__",1,.objectProto .lookupSetter)]

def addRestrictedFunctionProperties (fn : ObjectId) (r : Realm) : Program Unit := do
  let f := some (some r.throwTypeError)
  let d : Descriptor := ⟨.accessor f f,some false,some true⟩
  definePropertyOrThrow fn (key "caller") d
  definePropertyOrThrow fn (key "arguments") d

def installFunctionMethods (r : Realm) : Program Unit := do
  let p := r.functionProto
  installFunction r r.functionConstructor .functionCtor p 1 (lit "Function")
  installData r.functionConstructor (key "prototype") (.object p) false false
  installMethods r p [(lit "apply",2,.functionApply),(lit "bind",1,.functionBind),
                      (lit "call",1,.functionCall)]
  installData p (key "constructor") (.object r.functionConstructor)
  installMethods r p [(lit "toString",0,.functionString)]
  let check ← createBuiltinFunction r .functionHasInstance 1 (key "[Symbol.hasInstance]")
  installData p (.sym r.hasInstanceSymbol) (.object check) false false
  let ctor := r.asyncFunctionConstructor
  let proto := r.asyncFunctionProto
  installFunction r ctor .asyncFunctionCtor r.functionConstructor 1 (lit "AsyncFunction")
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some p)})
  installData ctor (key "prototype") (.object proto) false false
  installData proto (key "constructor") (.object ctor) false true
  installTag r proto (lit "AsyncFunction")

def allocateErrors (r : Realm) : Program Unit := do
  for kind in errorKinds do
    let ctorParent := if kind == .base then r.functionProto else r.errorConstructor .base
    let parent := if kind == .base then r.objectProto else r.errorProto .base
    installFunction r (r.errorConstructor kind) (.errorCtor kind) ctorParent kind.arity kind.name
    Program.issue (.newIntrinsic (r.errorProto kind) {base := Ordinary.create (some parent)})

def installErrors (r : Realm) : Program Unit := do
  for kind in errorKinds do
    let ctor := r.errorConstructor kind
    let proto := r.errorProto kind
    installData ctor (key "prototype") (.object proto) false false
    installData proto (key "constructor") (.object ctor)
    installData proto (key "message") (.string JSString.empty)
    installData proto (key "name") (.string kind.name)
  installMethods r (r.errorConstructor .base) [(lit "isError",1,.errorIsError)]
  installMethods r (r.errorProto .base) [(lit "toString",0,.errorString)]

def installArrayUnscopables (r : Realm) : Program Unit := do
  let table ← ordinaryObjectCreate none
  for name in [lit "at",lit "copyWithin",lit "entries",lit "fill",lit "find",lit "findIndex",
               lit "findLast",lit "findLastIndex",lit "flat",lit "flatMap",lit "includes",
               lit "keys",lit "toReversed",lit "toSorted",lit "toSpliced",lit "values"] do
    createDataPropertyOrThrow table (.str name) (.boolean true)
  installData r.arrayProto (.sym r.unscopablesSymbol) (.object table) false true

def installArray (r : Realm) : Program Unit := do
  let p := r.arrayProto
  installFunction r r.arrayConstructor .arrayCtor r.functionProto 1 (lit "Array")
  Program.issue (.newIntrinsic p {base := arrayBase (some r.objectProto) 0,flavor := .array})
  installFunction r r.arrayValues (.arrayIter .value) r.functionProto 0 (lit "values")
  installMethods r r.arrayConstructor [
    (lit "from",1,.arrayFrom),(lit "fromAsync",1,.arrayFromAsync),(lit "isArray",1,.arrayIsArray),(lit "of",0,.arrayOf)]
  installData r.arrayConstructor (key "prototype") (.object p) false false
  installAccessor r r.arrayConstructor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,op) in arrayMethods do
    match op with
    | .copyWithin => installData p (key "constructor") (.object r.arrayConstructor)
    | .every => installMethods r p [(lit "entries",0,.arrayIter .pair)]
    | .lastIndexOf => installMethods r p [(lit "keys",0,.arrayIter .key)]
    | .splice => installMethods r p [(lit "sort",1,.sort false false)]
    | .toSpliced => installMethods r p [(lit "toSorted",1,.sort false true)]
    | .unshift => installMethods r p [(lit "toString",0,.arrayToString)]
    | .replaceAt => installData p (key "values") (.object r.arrayValues)
    | _ => pure ()
    installMethods r p [(name,len,.array op)]
  installData p (.sym r.iteratorSymbol) (.object r.arrayValues)
  installArrayUnscopables r
  installMethods r r.arrayIteratorProto [(lit "next",0,.arrayNext)]
  installTag r r.arrayIteratorProto (lit "Array Iterator")

def installPromise (r : Realm) : Program Unit := do
  let ctor := r.promiseConstructor
  let proto := r.promiseProto
  installFunction r ctor .promiseCtor r.functionProto 1 (lit "Promise")
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  installMethods r ctor [(lit "all",1,.promiseCombine .all),
    (lit "allSettled",1,.promiseCombine .allSettled),(lit "any",1,.promiseCombine .any)]
  installData ctor (key "prototype") (.object proto) false false
  installMethods r ctor [(lit "race",1,.promiseCombine .race)]
  for (name,len,m) in promiseStaticMethods do installMethods r ctor [(name,len,.promiseMethod m)]
  installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,m) in promiseProtoMethods do
    installMethods r proto [(name,len,.promiseMethod m)]
    if m = .catchError then installData proto (key "constructor") (.object ctor)
  installTag r proto (lit "Promise")

def installGeneratorFamily (r : Realm) (asyncMode : Bool) : Program Unit := do
  let name := if asyncMode then lit "AsyncGeneratorFunction" else lit "GeneratorFunction"
  let tag := if asyncMode then lit "AsyncGenerator" else lit "Generator"
  let ctor := r.generatorFunctionConstructor asyncMode
  let fnProto := r.generatorFunctionProto asyncMode
  let proto := r.generatorProto asyncMode
  let parent := if asyncMode then r.asyncIteratorProto else r.iteratorProto
  installFunction r ctor (.generatorFunctionCtor asyncMode) r.functionConstructor 1 name
  Program.issue (.newIntrinsic fnProto {base := Ordinary.create (some r.functionProto)})
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some parent)})
  installData ctor (key "prototype") (.object fnProto) false false
  installData fnProto (key "constructor") (.object ctor) false true
  installData fnProto (key "prototype") (.object proto) false true
  installTag r fnProto name
  installData proto (key "constructor") (.object fnProto) false true
  if asyncMode then
    installMethods r proto [(lit "next",1,.generatorMethod true .next)]
  else
    installFunction r r.generatorNext (.generatorMethod false .next) r.functionProto 1 (lit "next")
    installData proto (key "next") (.object r.generatorNext)
  installMethods r proto [(lit "return",1,.generatorMethod asyncMode .returnValue),
    (lit "throw",1,.generatorMethod asyncMode .throwValue)]
  installTag r proto tag

def installAsyncIterator (r : Realm) : Program Unit := do
  let proto := r.asyncIteratorProto
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  let dispose ← createBuiltinFunction r (.asyncIterator .dispose) 0 (key "[Symbol.asyncDispose]")
  installData proto (.sym r.asyncDisposeSymbol) (.object dispose)
  let identity ← createBuiltinFunction r (.asyncIterator .identity) 0 (key "[Symbol.asyncIterator]")
  installData proto (.sym r.asyncIteratorSymbol) (.object identity)
  Program.issue (.newIntrinsic r.asyncFromSyncIteratorProto {base := Ordinary.create (some proto)})
  installMethods r r.asyncFromSyncIteratorProto [(lit "next",0,.asyncIterator .next),
    (lit "return",0,.asyncIterator .returnValue),(lit "throw",0,.asyncIterator .throwValue)]

def weakConstructorPresent (browser includeRef : Bool) (kind : WeakKind) :=
  kind != .ref || browser || includeRef

def installWeak (r : Realm) (kind : WeakKind) (includeRef : Bool := true) : Program Unit := do
  let ctor := r.weakConstructor kind
  let proto := r.weakProto kind
  installFunction r ctor (.weakCtor kind) r.functionProto kind.arity kind.name
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  installData ctor (key "prototype") (.object proto) false false
  if kind != .set && weakConstructorPresent r.browser includeRef kind then
    installData proto (key "constructor") (.object ctor)
  for (name,len,op) in weakMethods kind do
    installMethods r proto [(name,len,.weak op)]
    if op = .set .add then installData proto (key "constructor") (.object ctor)
  installTag r proto kind.name

def installDisposableStack (r : Realm) (asynchronous : Bool) : Program Unit := do
  let ctor := r.disposableConstructor asynchronous
  let proto := r.disposableProto asynchronous
  let name := disposableName asynchronous
  installFunction r ctor (.disposableCtor asynchronous) r.functionProto 0 name
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  installData ctor (key "prototype") (.object proto) false false
  for op in [DisposableMethod.adopt,.«defer»,.dispose,.disposed,.move,.use] do
    let label := op.name asynchronous
    if op = .disposed then
      installAccessor r proto (.str label) label (.disposable asynchronous op)
    else
      installMethods r proto [(label,op.arity,.disposable asynchronous op)]
    if op = .adopt then installData proto (key "constructor") (.object ctor)
  let sym := if asynchronous then r.asyncDisposeSymbol else r.disposeSymbol
  let dispose ← get proto (.str (DisposableMethod.dispose.name asynchronous))
  installData proto (.sym sym) dispose
  installTag r proto name

def installIterator (r : Realm) : Program Unit := do
  let ctor := r.iteratorConstructor
  let proto := r.iteratorProto
  installFunction r ctor .iteratorCtor r.functionProto 0 (lit "Iterator")
  installMethods r ctor [(lit "concat",0,.iteratorLazy .concat),(lit "from",1,.iteratorEager .fromSource)]
  installData ctor (key "prototype") (.object proto) false false
  installMethods r ctor [(lit "zip",1,.iteratorZip false),(lit "zipKeyed",1,.iteratorZip true)]
  installMethods r r.wrapForValidIteratorProto
    [(lit "next",0,.iteratorEager .wrapNext),(lit "return",0,.iteratorEager .wrapReturn)]
  installMethods r r.iteratorHelperProto [(lit "next",0,.helperNext),(lit "return",0,.helperReturn)]
  installTag r r.iteratorHelperProto (lit "Iterator Helper")
  let lazyMethods := iteratorLazyMethods.map fun (s,len,m) => (s,len,Builtin.iteratorLazy m)
  let eagerMethods := iteratorEagerMethods.map fun (s,len,m) => (s,len,Builtin.iteratorEager m)
  let methods := (lazyMethods ++ eagerMethods).mergeSort fun x y => decide (x.1.val ≤ y.1.val)
  for (name,len,op) in methods do
    installMethods r proto [(name,len,op)]
    if name = lit "chunks" then
      installAccessor r proto (key "constructor") (lit "constructor")
        (.iteratorEager .getConstructor) (some (.iteratorEager .setConstructor))
  let dispose ← createBuiltinFunction r (.iteratorEager .dispose) 0 (key "[Symbol.dispose]")
  installData proto (.sym r.disposeSymbol) (.object dispose)
  let identity ← createBuiltinFunction r .iteratorIdentity 0 (key "[Symbol.iterator]")
  installData proto (.sym r.iteratorSymbol) (.object identity)
  installAccessor r proto (.sym r.tagSymbol) (lit "[Symbol.toStringTag]")
    (.iteratorEager .getTag) (some (.iteratorEager .setTag))

def installArrayBuffer (r : Realm) (shared : Bool) : Program Unit := do
  let ctor := if shared then r.sharedArrayBufferConstructor else r.arrayBufferConstructor
  let proto := if shared then r.sharedArrayBufferProto else r.arrayBufferProto
  let name := if shared then lit "SharedArrayBuffer" else lit "ArrayBuffer"
  installFunction r ctor (.arrayBufferCtor shared) r.functionProto 1 name
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  unless shared do installMethods r ctor [(lit "isView",1,.arrayBuffer .isView)]
  installData ctor (key "prototype") (.object proto) false false
  installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (label,arity,op) in arrayBufferProperties shared do
    match arity with
    | some n => installMethods r proto [(label,n,.arrayBuffer op)]
    | none => installAccessor r proto (.str label) label (.arrayBuffer op)
    if op = .byteLength shared then installData proto (key "constructor") (.object ctor)
  installTag r proto name

def installDataView (r : Realm) : Program Unit := do
  let ctor := r.dataViewConstructor
  let proto := r.dataViewProto
  installFunction r ctor .dataViewCtor r.functionProto 1 (lit "DataView")
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  installData ctor (key "prototype") (.object proto) false false
  for op in DataViewMethod.getters do
    installAccessor r proto (.str op.name) op.name (.dataView op)
  installData proto (key "constructor") (.object ctor)
  for op in DataViewMethod.methods do
    installMethods r proto [(op.name,op.arity,.dataView op)]
  installTag r proto (lit "DataView")

def installTypedConstructor (r : Realm) (t : Buffer.Element) : Program Unit := do
  let ctor := r.typedConstructor t
  let proto := r.typedProto t
  installFunction r ctor (.typedArrayCtor (some t)) r.typedArrayConstructor 3 (typedArrayName t)
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.typedArrayProto)})
  let bytes := Value.number (Number.ofInt t.size)
  installData ctor (key "BYTES_PER_ELEMENT") bytes false false
  installData ctor (key "prototype") (.object proto) false false
  installData proto (key "BYTES_PER_ELEMENT") bytes false false
  installData proto (key "constructor") (.object ctor)
  if t = .u8 then
    for op in Uint8Method.staticMethods do installMethods r ctor [(op.name,op.arity,.uint8 op)]
    for op in Uint8Method.methods do installMethods r proto [(op.name,op.arity,.uint8 op)]

def installTypedArrays (r : Realm) : Program Unit := do
  let ctor := r.typedArrayConstructor
  let proto := r.typedArrayProto
  installFunction r ctor (.typedArrayCtor none) r.functionProto 0 (lit "TypedArray")
  Program.issue (.newIntrinsic proto {base := Ordinary.create (some r.objectProto)})
  for (name,len,m) in typedStaticMethods do installMethods r ctor [(name,len,.typedMethod m)]
  installData ctor (key "prototype") (.object proto) false false
  installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,m) in typedMethods do
    match m with
    | .copyWithin =>
      for (label,op) in typedGetters do
        unless op = .length do installAccessor r proto (.str label) label (.typedMethod op)
      installData proto (key "constructor") (.object ctor)
    | .map => installAccessor r proto lengthKey (lit "length") (.typedMethod .length)
    | .subarray => installMethods r proto [(lit "sort",1,.sort true false)]
    | .values =>
      installMethods r proto [(lit "toSorted",1,.sort true true)]
      installData proto toStringKey (← get r.arrayProto toStringKey)
    | _ => pure ()
    installMethods r proto [(name,len,.typedMethod m)]
  installData proto (.sym r.iteratorSymbol) (← get proto (key "values"))
  installAccessor r proto (.sym r.tagSymbol) (lit "[Symbol.toStringTag]") (.typedMethod .tag)
  for t in Buffer.Element.all do installTypedConstructor r t

def installAtomics (r : Realm) : Program Unit := do
  Program.issue (.newIntrinsic r.atomicsObject {base := Ordinary.create (some r.objectProto)})
  for (name,len,op) in atomicMethods do
    if op == .or then installMethods r r.atomicsObject [(lit "notify",3,.atomicNotify)]
    if op == .xor then installMethods r r.atomicsObject [(lit "wait",4,.atomicWait false),(lit "waitAsync",4,.atomicWait true)]
    installMethods r r.atomicsObject [(name,len,.atomics op)]
  installTag r r.atomicsObject (lit "Atomics")

/-- Individual Annex B built-ins that a non-browser host may provide.
A browser includes every one regardless of these options. -/
structure LegacyBuiltins where
  escape : Bool := false
  unescape : Bool := false
  strings : LegacyStringMethod → Bool := fun _ => false
  trimLeft : Bool := false
  trimRight : Bool := false
  compile : Bool := false
  getYear : Bool := false
  setYear : Bool := false
  toGMTString : Bool := false

def installRegExp (r : Realm) (extra : LegacyBuiltins := {}) : Program Unit := do
  let ctor := r.regExpConstructor
  let p := r.regExpProto
  let iter := r.regExpStringIteratorProto
  installFunction r ctor .regExpCtor r.functionProto 2 (lit "RegExp")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto)})
  installMethods r ctor [(lit "escape",1,.regExpMethod .escape)]
  installData ctor (key "prototype") (.object p) false false
  installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  if r.browser || extra.compile then installMethods r p [(lit "compile",2,.regExpMethod .compile)]
  installData p (key "constructor") (.object ctor)
  installAccessor r p (key "dotAll") (lit "dotAll") (.regExpMethod (.hasFlag 115))
  installMethods r p [(lit "exec",1,.regExpMethod .exec)]
  installAccessor r p (key "flags") (lit "flags") (.regExpMethod .flags)
  for (name,u) in [(lit "global",103),(lit "hasIndices",100),(lit "ignoreCase",105),
                    (lit "multiline",109)] do
    installAccessor r p (.str name) name (.regExpMethod (.hasFlag u))
  installAccessor r p (key "source") (lit "source") (.regExpMethod .source)
  installAccessor r p (key "sticky") (lit "sticky") (.regExpMethod (.hasFlag 121))
  installMethods r p [(lit "test",1,.regExpMethod .test),(lit "toString",0,.regExpMethod .toString)]
  installAccessor r p (key "unicode") (lit "unicode") (.regExpMethod (.hasFlag 117))
  installAccessor r p (key "unicodeSets") (lit "unicodeSets") (.regExpMethod (.hasFlag 118))
  for (symbol,name,len,op) in [
      (r.matchSymbol,lit "[Symbol.match]",1,RegExpMethod.matchOne),
      (r.matchAllSymbol,lit "[Symbol.matchAll]",1,.matchAll),
      (r.replaceSymbol,lit "[Symbol.replace]",2,.replace),
      (r.searchSymbol,lit "[Symbol.search]",1,.search),
      (r.splitSymbol,lit "[Symbol.split]",2,.split)] do
    let fn ← createBuiltinFunction r (.regExpMethod op) len (.str name)
    installData p (.sym symbol) (.object fn)
  Program.issue (.newIntrinsic iter {base := Ordinary.create (some r.iteratorProto)})
  installMethods r iter [(lit "next",0,.regExpMethod .iteratorNext)]
  installTag r iter (lit "RegExp String Iterator")

def installString (r : Realm) (extra : LegacyBuiltins := {}) : Program Unit := do
  let p := r.stringProto
  let len : Property := ⟨.data (.number Number.zero) false,false,false⟩
  let base := (Ordinary.create (some r.objectProto)).put lengthKey len
  Program.issue (.newIntrinsic p {base,flavor := .string JSString.empty})
  installFunction r r.stringConstructor .stringCtor r.functionProto 1 (lit "String")
  for op in StringStatic.all do
    if op == .raw then installData r.stringConstructor (key "prototype") (.object p) false false
    installMethods r r.stringConstructor [(op.name,op.arity,.stringStatic op)]
  for op in StringMethod.all do
    if op == .padEnd then
      installMethods r p [(lit "localeCompare",1,.localeCompare),(lit "match",1,.stringPattern .matchOne),
        (lit "matchAll",1,.stringPattern .matchAll),(lit "normalize",0,.normalize)]
    if op == .slice then installMethods r p [(lit "search",1,.stringPattern .search)]
    if op == .toString then
      installMethods r p [(lit "toLocaleLowerCase",0,.localeLower),(lit "toLocaleUpperCase",0,.localeUpper),
                          (lit "toLowerCase",0,.stringLower)]
    if op == .toWellFormed then installMethods r p [(lit "toUpperCase",0,.stringUpper)]
    if op == .endsWith then installData p (key "constructor") (.object r.stringConstructor)
    let method ← createBuiltinFunction r (.stringMethod op) op.arity (.str op.name)
    installData p (.str op.name) (.object method)
    if (r.browser || extra.trimRight) && op == .trimEnd then installData p (key "trimRight") (.object method)
    if (r.browser || extra.trimLeft) && op == .trimStart then installData p (key "trimLeft") (.object method)
  for op in LegacyStringMethod.all do
    if r.browser || extra.strings op then
      installMethods r p [(op.name,op.arity,.legacyString op)]
  let iter ← createBuiltinFunction r .stringIter 0 (key "[Symbol.iterator]")
  installData p (.sym r.iteratorSymbol) (.object iter)
  installMethods r r.stringIteratorProto [(lit "next",0,.stringNext)]
  installTag r r.stringIteratorProto (lit "String Iterator")

def installDate (r : Realm) (legacy : Bool) (extra : LegacyBuiltins := {}) : Program Unit := do
  let p := r.dateProto
  let ctor := r.dateConstructor
  installFunction r ctor .dateCtor r.functionProto 7 (lit "Date")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto)})
  installMethods r ctor [(lit "now",0,.dateNow),(lit "parse",1,.dateParse)]
  installData ctor (key "prototype") (.object p) false false
  installMethods r ctor [(lit "UTC",7,.dateUTC)]
  installData p (key "constructor") (.object ctor)
  for (name,len,op) in dateMethods do
    let f ← createBuiltinFunction r (.date op) len (.str name)
    installData p (.str name) (.object f)
    if (legacy || extra.toGMTString) && op == .toUTCString then installData p (key "toGMTString") (.object f)
  for (name,len,op) in LocaleFormat.dateMethods do
    installMethods r p [(name,len,.localeFormat op)]
  let selected := legacyDateMethods.filter fun (_,_,op) =>
    legacy || (if op == .getYear then extra.getYear else extra.setYear)
  for (name,len,op) in localDateMethods ++ selected do
    installMethods r p [(name,len,.localDate op)]
  let conv ← createBuiltinFunction r (.date .toPrimitive) 1 (key "[Symbol.toPrimitive]")
  installData p (.sym r.options.toPrimitiveSymbol) (.object conv) false true

def installMath (r : Realm) : Program Unit := do
  let m := r.mathObject
  Program.issue (.newIntrinsic m {base := Ordinary.create (some r.objectProto)})
  for (name,n) in mathConstants do installData m (.str name) (.number n) false false
  installTag r m (lit "Math")
  for (name,len,op) in mathMethodsBeforeRandom do installMethods r m [(name,len,.math op)]
  installMethods r m [(lit "random",0,.mathRandom)]
  for (name,len,op) in mathMethodsAfterRandom do installMethods r m [(name,len,.math op)]

def installBoolean (r : Realm) : Program Unit := do
  let ctor := r.booleanConstructor
  let p := r.booleanProto
  installFunction r ctor .booleanCtor r.functionProto 1 (lit "Boolean")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto),
                                  primitive := some (.boolean false)})
  installData ctor (key "prototype") (.object p) false false
  installData p (key "constructor") (.object ctor)
  installMethods r p [(lit "toString",0,.booleanString),(lit "valueOf",0,.booleanValue)]

def installSymbol (r : Realm) : Program Unit := do
  let ctor := r.symbolConstructor
  let p := r.symbolProto
  installFunction r ctor .symbolCtor r.functionProto 0 (lit "Symbol")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto)})
  for (name,s,_) in wellKnownSymbols r do
    if name == lit "hasInstance" then installMethods r ctor [(lit "for",1,.symbolFor)]
    if name == lit "match" then installMethods r ctor [(lit "keyFor",1,.symbolKeyFor)]
    if name == lit "replace" then installData ctor (key "prototype") (.object p) false false
    installData ctor (.str name) (.symbol s) false false
  installData p (key "constructor") (.object ctor)
  installAccessor r p (key "description") (lit "description") .symbolDescription
  installMethods r p [(lit "toString",0,.symbolString),(lit "valueOf",0,.symbolValue)]
  let conv ← createBuiltinFunction r .symbolValue 1 (key "[Symbol.toPrimitive]")
  installData p (.sym r.options.toPrimitiveSymbol) (.object conv) false true
  installTag r p (lit "Symbol")

def installNumber (r : Realm) : Program Unit := do
  let ctor := r.numberConstructor
  let p := r.numberProto
  installFunction r ctor .numberCtor r.functionProto 1 (lit "Number")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto),
                                  primitive := some (.number Number.zero)})
  for (name,v) in numberConstants do
    if name == lit "MAX_SAFE_INTEGER" then
      installMethods r ctor [(lit "isFinite",1,.numberIsFinite),(lit "isInteger",1,.numberIsInteger),
                             (lit "isNaN",1,.numberIsNaN),(lit "isSafeInteger",1,.numberIsSafe)]
    if name == lit "POSITIVE_INFINITY" then
      installData ctor (key "parseFloat") (.object (r.globalFunction .parseFloat))
      installData ctor (key "parseInt") (.object (r.globalFunction .parseInt))
    installData ctor (.str name) (.number v) false false
  installData ctor (key "prototype") (.object p) false false
  installData p (key "constructor") (.object ctor)
  installMethods r p [(lit "toExponential",1,.numberExponential),(lit "toFixed",1,.numberFixed),
                      (lit "toLocaleString",0,.localeFormat .number),
                      (lit "toPrecision",1,.numberPrecision),(lit "toString",1,.numberString),
                      (lit "valueOf",0,.numberValue)]

def installBigInt (r : Realm) : Program Unit := do
  let ctor := r.bigintConstructor
  let p := r.bigintProto
  installFunction r ctor .bigintCtor r.functionProto 1 (lit "BigInt")
  Program.issue (.newIntrinsic p {base := Ordinary.create (some r.objectProto)})
  installMethods r ctor [(lit "asIntN",2,.bigintAsIntN),(lit "asUintN",2,.bigintAsUintN)]
  installData ctor (key "prototype") (.object p) false false
  installData p (key "constructor") (.object ctor)
  installMethods r p [(lit "toLocaleString",0,.localeFormat .bigint),(lit "toString",0,.bigintString),(lit "valueOf",0,.bigintValue)]
  installTag r p (lit "BigInt")

def installJSON (r : Realm) : Program Unit := do
  installMethods r r.jsonObject [
    (lit "isRawJSON",1,.jsonIsRaw),(lit "parse",2,.jsonParse),(lit "rawJSON",1,.jsonRaw),(lit "stringify",3,.jsonStringify)]
  installTag r r.jsonObject (lit "JSON")

def globalFunctions (browser : Bool) (extra : LegacyBuiltins := {}) : List (JSString × Nat × GlobalFunction) :=
  [(lit "isFinite",1,.isFinite),(lit "isNaN",1,.isNaN),
   (lit "parseFloat",1,.parseFloat),(lit "parseInt",2,.parseInt),
   (lit "decodeURI",1,.decodeURI),(lit "decodeURIComponent",1,.decodeURIComponent),
   (lit "encodeURI",1,.encodeURI),(lit "encodeURIComponent",1,.encodeURIComponent)] ++
  (if browser || extra.escape then [(lit "escape",1,.escape)] else []) ++
  (if browser || extra.unescape then [(lit "unescape",1,.unescape)] else [])

/-- Named identities in CreateIntrinsics are constrained to be
fresh by the execution relation, including all mutually referring prototypes. -/
def createCoreIntrinsics (r : Realm) (legacyProto legacyAccessors : Bool)
    (legacyDate : Bool := false) (extra : LegacyBuiltins := {})
    (weakRefConstructor : Bool := true) : Program Unit := do
  for (_,s,desc) in wellKnownSymbols r do Program.issue (.wellKnown ⟨desc,s⟩)
  Program.issue (.newIntrinsic r.objectProto {base := Ordinary.create none, flavor := .immutablePrototype})
  installFunction r r.functionProto .functionProto r.objectProto 0 JSString.empty
  installFunction r r.throwTypeError .throwTypeError r.functionProto 0 JSString.empty
  checkSuccess (setIntegrityLevel r.throwTypeError .frozen)
  installFunction r r.objectConstructor .objectCtor r.functionProto 1 (lit "Object")
  installFunction r r.proxyConstructor .proxyCtor r.functionProto 2 (lit "Proxy")
  installFunction r r.mapConstructor .mapCtor r.functionProto 0 (lit "Map")
  installFunction r r.setConstructor .setCtor r.functionProto 0 (lit "Set")
  for o in [r.iteratorProto,r.mapProto,r.setProto,r.reflectObject,r.jsonObject] do
    Program.issue (.newIntrinsic o {base := Ordinary.create (some r.objectProto)})
  for o in [r.mapIteratorProto,r.setIteratorProto,r.forInIteratorProto,r.arrayIteratorProto,r.stringIteratorProto,
            r.wrapForValidIteratorProto,r.iteratorHelperProto] do
    Program.issue (.newIntrinsic o {base := Ordinary.create (some r.iteratorProto)})
  allocateErrors r
  installErrors r
  installFunctionMethods r
  installObject r legacyProto legacyAccessors
  installReflection r
  installIterator r
  installAsyncIterator r
  installGeneratorFamily r false
  installGeneratorFamily r true
  installPromise r
  for kind in WeakKind.all do installWeak r kind weakRefConstructor
  installDisposableStack r false
  installDisposableStack r true
  installMethods r r.forInIteratorProto [(lit "next",0,.forInNext)]
  installMap r
  installSet r
  installArray r
  installArrayBuffer r false
  installArrayBuffer r true
  installTypedArrays r
  installDataView r
  installAtomics r
  installRegExp r extra
  installString r extra
  installJSON r
  installFunction r r.evalFunction .eval r.functionProto 1 (lit "eval")
  for (name,len,op) in globalFunctions r.browser extra do
    installFunction r (r.globalFunction op) (.globalFn op) r.functionProto len name
  installBoolean r
  installSymbol r
  installNumber r
  installBigInt r
  installMath r
  installDate r (r.browser || legacyDate) extra
  addRestrictedFunctionProperties r.functionProto r

def installGlobalValues (r : Realm) (thisValue : ObjectId) : Program Unit := do
  installData r.globalObject (key "globalThis") (.object thisValue)
  installData r.globalObject (key "Infinity") (.number (.inf false)) false false
  installData r.globalObject (key "NaN") (.number .nan) false false
  installData r.globalObject (key "undefined") .undefined false false

/-- #sec-sharedarraybuffer-constructor. Only a host that does not
provide concurrent access may omit this property of the global object.
The intrinsic itself is created unconditionally. -/
inductive SharedAccess where
  | concurrent
  | nonconcurrent (expose : Bool)
  deriving DecidableEq

def SharedAccess.exposed : SharedAccess → Bool
  | .concurrent => true
  | .nonconcurrent expose => expose

def SharedAccess.bindings (access : SharedAccess) : List Intrinsic :=
  if access.exposed then Intrinsic.constructors
  else Intrinsic.constructors.filter (· != .SharedArrayBuffer)

def globalConstructors (r : Realm) (access : SharedAccess := .concurrent) : List (JSString × ObjectId) :=
  access.bindings.map (Intrinsic.binding r)

/-- The global value properties, functions, constructors and namespaces
are defined in specification order. Annex B adds escape and unescape. -/
def setDefaultGlobalBindings (r : Realm) (thisValue : ObjectId) (extra : LegacyBuiltins := {})
    (access : SharedAccess := .concurrent) : Program Unit := do
  installGlobalValues r thisValue
  installData r.globalObject (key "eval") (.object r.evalFunction)
  for (name,_,op) in globalFunctions r.browser extra do
    installData r.globalObject (.str name) (.object (r.globalFunction op))
  for (name,obj) in globalConstructors r access do installData r.globalObject (.str name) (.object obj)
  for i in Intrinsic.others do
    let (name,obj) := i.binding r
    installData r.globalObject (.str name) (.object obj)

/-- Host-supplied objects are created at their designated identities.
This models the initialization sequence for the represented realm slots. -/
structure RealmHooks where
  sharedAccess : SharedAccess := .concurrent
  weakRefConstructor : Bool := true
  legacyBuiltins : LegacyBuiltins := {}
  createGlobal : Option (Realm → Program Unit) := none
  createThis : Option (Realm → Program ObjectId) := none
  addProperties : Realm → Program Unit := fun _ => pure ()

/-- A host may choose the prototype. A global object itself must have
[[Prototype]] and must lack [[Call]] and [[Construct]]. -/
def validGlobal (c : Cell) : Bool :=
  !c.callable && !c.constructor && match c.flavor with
    | .proxy _ | .moduleNamespace .. => false
    | _ => true

/-- The host's chosen global must actually exist and satisfy the
global-object constraints before it can be used by subsequent steps. -/
def RealmHooks.makeGlobal (hooks : RealmHooks) (r : Realm) : Program Unit :=
  match hooks.createGlobal with
  | some create => do
    HostLayer.checked (create r)
    unless validGlobal (← read r.globalObject) do return ← required none
  | none => Program.issue (.newIntrinsic r.globalObject (ordinaryWithSlots (some r.objectProto) []))

/-- A custom global this may be a different object. Require a live object,
without imposing any of the global object's method restrictions on it. -/
def RealmHooks.makeThis (hooks : RealmHooks) (r : Realm) : Program ObjectId :=
  match hooks.createThis with
  | some create => do
    let value ← HostLayer.checked (create r)
    let _ ← read value
    return value
  | none => pure r.globalObject

def RealmHooks.prepare (hooks : RealmHooks) (r : Realm)
    (continueWith : ObjectId → Program Unit) : Program Unit := do
  Program.issue (.registerRealm r)
  let stack ← Program.issue .contexts
  Program.issue (.replaceContexts ({realm := r} :: stack))
  hooks.makeGlobal r
  let thisValue ← hooks.makeThis r
  Program.issue (.newGlobalEnv r.globalEnv (.create r.globalObject thisValue))
  continueWith thisValue

def initializeHostDefinedRealm (r : Realm) (hooks : RealmHooks := {})
    (legacyProto legacyAccessors legacyDate : Bool := false) : Program Unit := do
  createCoreIntrinsics r (r.browser || legacyProto) (r.browser || legacyAccessors) legacyDate hooks.legacyBuiltins
    hooks.weakRefConstructor
  hooks.prepare r fun thisValue => do
    setDefaultGlobalBindings r thisValue hooks.legacyBuiltins hooks.sharedAccess
    HostLayer.checked (hooks.addProperties r)

end Ecma262.Runtime

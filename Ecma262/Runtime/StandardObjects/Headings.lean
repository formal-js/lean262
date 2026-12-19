module

public import Ecma262.Runtime.Intrinsics

@[expose] public section

namespace Ecma262.Runtime.StandardObjects

/-- Counts in a function heading and an optional explicit length override.
The argument list is never padded or truncated before the algorithm runs. -/
structure Heading where
  required : Nat
  optional : Nat := 0
  rest : Bool := false
  overrideLength : Option Nat := none
  deriving DecidableEq

def Heading.length (spec : Heading) : Nat := spec.overrideLength.getD spec.required

def params (n : Nat) (optional : Nat := 0) (overrideLength : Option Nat := none) : Heading :=
  {required := n, optional, overrideLength}

def variadic (n : Nat) (overrideLength : Option Nat := none) : Heading :=
  {required := n,rest := true,overrideLength}

abbrev Methods := List (JSString × Heading)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def bigIntPrototypeMethods : Methods := [
    (lit "toLocaleString",params 0 2), (lit "toString",params 0 1), (lit "valueOf",params 0)]

/-- String-keyed functions from the pinned built-in headings, counted
before the optional brackets and rest parameters. Overrides are taken
from the local descriptions. Includes aliases with headings. Other
aliases, symbols, accessors, constructors and Legacy features are separate.
This is independent of the initializer's name/arity/behaviour tables. -/
def methods (r : Realm) : List (ObjectId × Methods) := [
  (r.forInIteratorProto,[(lit "next",params 0)]),
  (r.objectConstructor,[
    (lit "assign",variadic 1 (some 2)), (lit "create",params 2), (lit "defineProperties",params 2),
    (lit "defineProperty",params 3), (lit "entries",params 1), (lit "freeze",params 1),
    (lit "fromEntries",params 1), (lit "getOwnPropertyDescriptor",params 2),
    (lit "getOwnPropertyDescriptors",params 1), (lit "getOwnPropertyNames",params 1),
    (lit "getOwnPropertySymbols",params 1), (lit "getPrototypeOf",params 1),
    (lit "groupBy",params 2), (lit "hasOwn",params 2), (lit "is",params 2),
    (lit "isExtensible",params 1), (lit "isFrozen",params 1), (lit "isSealed",params 1),
    (lit "keys",params 1), (lit "preventExtensions",params 1), (lit "seal",params 1),
    (lit "setPrototypeOf",params 2), (lit "values",params 1)]),
  (r.objectProto,[
    (lit "hasOwnProperty",params 1), (lit "isPrototypeOf",params 1),
    (lit "propertyIsEnumerable",params 1), (lit "toLocaleString",params 0 2),
    (lit "toString",params 0), (lit "valueOf",params 0)]),
  (r.functionProto,[
    (lit "apply",params 2), (lit "bind",variadic 1), (lit "call",variadic 1),
    (lit "toString",params 0)]),
  (r.booleanProto,[
    (lit "toString",params 0), (lit "valueOf",params 0)]),
  (r.symbolConstructor,[
    (lit "for",params 1), (lit "keyFor",params 1)]),
  (r.symbolProto,[
    (lit "toString",params 0), (lit "valueOf",params 0)]),
  (r.errorConstructor .base,[
    (lit "isError",params 1)]),
  (r.errorProto .base,[
    (lit "toString",params 0)]),
  (r.numberConstructor,[
    (lit "isFinite",params 1), (lit "isInteger",params 1), (lit "isNaN",params 1),
    (lit "isSafeInteger",params 1), (lit "parseFloat",params 1), (lit "parseInt",params 2)]),
  (r.numberProto,[
    (lit "toExponential",params 1), (lit "toFixed",params 1), (lit "toLocaleString",params 0 2),
    (lit "toPrecision",params 1), (lit "toString",params 0 1 (some 1)), (lit "valueOf",params 0)]),
  (r.bigintConstructor,[
    (lit "asIntN",params 2), (lit "asUintN",params 2)]),
  (r.bigintProto,bigIntPrototypeMethods),
  (r.mathObject,[
    (lit "abs",params 1), (lit "acos",params 1), (lit "acosh",params 1), (lit "asin",params 1),
    (lit "asinh",params 1), (lit "atan",params 1), (lit "atanh",params 1), (lit "atan2",params 2),
    (lit "cbrt",params 1), (lit "ceil",params 1), (lit "clz32",params 1), (lit "cos",params 1),
    (lit "cosh",params 1), (lit "exp",params 1), (lit "expm1",params 1), (lit "floor",params 1),
    (lit "fround",params 1), (lit "f16round",params 1), (lit "hypot",variadic 0 (some 2)),
    (lit "imul",params 2), (lit "log",params 1), (lit "log1p",params 1), (lit "log10",params 1),
    (lit "log2",params 1), (lit "max",variadic 0 (some 2)), (lit "min",variadic 0 (some 2)),
    (lit "pow",params 2), (lit "random",params 0), (lit "round",params 1), (lit "sign",params 1),
    (lit "sin",params 1), (lit "sinh",params 1), (lit "sqrt",params 1), (lit "sumPrecise",params 1),
    (lit "tan",params 1), (lit "tanh",params 1), (lit "trunc",params 1)]),
  (r.dateConstructor,[
    (lit "now",params 0), (lit "parse",params 1), (lit "UTC",params 1 6 (some 7))]),
  (r.dateProto,[
    (lit "getDate",params 0), (lit "getDay",params 0), (lit "getFullYear",params 0),
    (lit "getHours",params 0), (lit "getMilliseconds",params 0), (lit "getMinutes",params 0),
    (lit "getMonth",params 0), (lit "getSeconds",params 0), (lit "getTime",params 0),
    (lit "getTimezoneOffset",params 0), (lit "getUTCDate",params 0), (lit "getUTCDay",params 0),
    (lit "getUTCFullYear",params 0), (lit "getUTCHours",params 0),
    (lit "getUTCMilliseconds",params 0), (lit "getUTCMinutes",params 0),
    (lit "getUTCMonth",params 0), (lit "getUTCSeconds",params 0), (lit "setDate",params 1),
    (lit "setFullYear",params 1 2 (some 3)), (lit "setHours",params 1 3 (some 4)),
    (lit "setMilliseconds",params 1), (lit "setMinutes",params 1 2 (some 3)),
    (lit "setMonth",params 1 1 (some 2)), (lit "setSeconds",params 1 1 (some 2)),
    (lit "setTime",params 1), (lit "setUTCDate",params 1),
    (lit "setUTCFullYear",params 1 2 (some 3)), (lit "setUTCHours",params 1 3 (some 4)),
    (lit "setUTCMilliseconds",params 1), (lit "setUTCMinutes",params 1 2 (some 3)),
    (lit "setUTCMonth",params 1 1 (some 2)), (lit "setUTCSeconds",params 1 1 (some 2)),
    (lit "toDateString",params 0), (lit "toISOString",params 0), (lit "toJSON",params 1),
    (lit "toLocaleDateString",params 0 2), (lit "toLocaleString",params 0 2),
    (lit "toLocaleTimeString",params 0 2), (lit "toString",params 0), (lit "toTimeString",params 0),
    (lit "toUTCString",params 0), (lit "valueOf",params 0)]),
  (r.stringConstructor,[
    (lit "fromCharCode",variadic 0 (some 1)), (lit "fromCodePoint",variadic 0 (some 1)),
    (lit "raw",variadic 1)]),
  (r.stringProto,[
    (lit "at",params 1), (lit "charAt",params 1), (lit "charCodeAt",params 1),
    (lit "codePointAt",params 1), (lit "concat",variadic 0 (some 1)), (lit "endsWith",params 1 1),
    (lit "includes",params 1 1), (lit "indexOf",params 1 1), (lit "isWellFormed",params 0),
    (lit "lastIndexOf",params 1 1), (lit "localeCompare",params 1 2), (lit "match",params 1),
    (lit "matchAll",params 1), (lit "normalize",params 0 1), (lit "padEnd",params 1 1),
    (lit "padStart",params 1 1), (lit "repeat",params 1), (lit "replace",params 2),
    (lit "replaceAll",params 2), (lit "search",params 1), (lit "slice",params 2),
    (lit "split",params 2), (lit "startsWith",params 1 1), (lit "substring",params 2),
    (lit "toLocaleLowerCase",params 0 2), (lit "toLocaleUpperCase",params 0 2),
    (lit "toLowerCase",params 0), (lit "toString",params 0), (lit "toUpperCase",params 0),
    (lit "toWellFormed",params 0), (lit "trim",params 0), (lit "trimEnd",params 0),
    (lit "trimStart",params 0), (lit "valueOf",params 0)]),
  (r.stringIteratorProto,[
    (lit "next",params 0)]),
  (r.regExpConstructor,[
    (lit "escape",params 1)]),
  (r.regExpProto,[
    (lit "exec",params 1), (lit "test",params 1), (lit "toString",params 0)]),
  (r.regExpStringIteratorProto,[
    (lit "next",params 0)]),
  (r.arrayConstructor,[
    (lit "from",params 1 2), (lit "fromAsync",params 1 2), (lit "isArray",params 1),
    (lit "of",variadic 0)]),
  (r.arrayProto,[
    (lit "at",params 1), (lit "concat",variadic 0 (some 1)), (lit "copyWithin",params 2 1),
    (lit "entries",params 0), (lit "every",params 1 1), (lit "fill",params 1 2),
    (lit "filter",params 1 1), (lit "find",params 1 1), (lit "findIndex",params 1 1),
    (lit "findLast",params 1 1), (lit "findLastIndex",params 1 1), (lit "flat",params 0 1),
    (lit "flatMap",params 1 1), (lit "forEach",params 1 1), (lit "includes",params 1 1),
    (lit "indexOf",params 1 1), (lit "join",params 1), (lit "keys",params 0),
    (lit "lastIndexOf",params 1 1), (lit "map",params 1 1), (lit "pop",params 0),
    (lit "push",variadic 0 (some 1)), (lit "reduce",params 1 1), (lit "reduceRight",params 1 1),
    (lit "reverse",params 0), (lit "shift",params 0), (lit "slice",params 2),
    (lit "some",params 1 1), (lit "sort",params 1), (lit "splice",variadic 2),
    (lit "toLocaleString",params 0 2), (lit "toReversed",params 0), (lit "toSorted",params 1),
    (lit "toSpliced",variadic 2), (lit "toString",params 0), (lit "unshift",variadic 0 (some 1)),
    (lit "values",params 0), (lit "with",params 2)]),
  (r.arrayIteratorProto,[
    (lit "next",params 0)]),
  (r.typedArrayConstructor,[
    (lit "from",params 1 2), (lit "of",variadic 0)]),
  (r.typedArrayProto,[
    (lit "at",params 1), (lit "copyWithin",params 2 1), (lit "entries",params 0),
    (lit "every",params 1 1), (lit "fill",params 1 2), (lit "filter",params 1 1),
    (lit "find",params 1 1), (lit "findIndex",params 1 1), (lit "findLast",params 1 1),
    (lit "findLastIndex",params 1 1), (lit "forEach",params 1 1), (lit "includes",params 1 1),
    (lit "indexOf",params 1 1), (lit "join",params 1), (lit "keys",params 0),
    (lit "lastIndexOf",params 1 1), (lit "map",params 1 1), (lit "reduce",params 1 1),
    (lit "reduceRight",params 1 1), (lit "reverse",params 0), (lit "set",params 1 1),
    (lit "slice",params 2), (lit "some",params 1 1), (lit "sort",params 1),
    (lit "subarray",params 2), (lit "toLocaleString",params 0 2), (lit "toReversed",params 0),
    (lit "toSorted",params 1), (lit "toString",params 0), (lit "values",params 0),
    (lit "with",params 2)]),
  (r.typedConstructor .u8,[
    (lit "fromBase64",params 1 1), (lit "fromHex",params 1)]),
  (r.typedProto .u8,[
    (lit "setFromBase64",params 1 1), (lit "setFromHex",params 1), (lit "toBase64",params 0 1),
    (lit "toHex",params 0)]),
  (r.mapConstructor,[
    (lit "groupBy",params 2)]),
  (r.mapProto,[
    (lit "clear",params 0), (lit "delete",params 1), (lit "entries",params 0),
    (lit "forEach",params 1 1), (lit "get",params 1), (lit "getOrInsert",params 2),
    (lit "getOrInsertComputed",params 2), (lit "has",params 1), (lit "keys",params 0),
    (lit "set",params 2), (lit "values",params 0)]),
  (r.mapIteratorProto,[
    (lit "next",params 0)]),
  (r.setProto,[
    (lit "add",params 1), (lit "clear",params 0), (lit "delete",params 1),
    (lit "difference",params 1), (lit "entries",params 0), (lit "forEach",params 1 1),
    (lit "has",params 1), (lit "intersection",params 1), (lit "isDisjointFrom",params 1),
    (lit "isSubsetOf",params 1), (lit "isSupersetOf",params 1), (lit "keys",params 0),
    (lit "symmetricDifference",params 1), (lit "union",params 1), (lit "values",params 0)]),
  (r.setIteratorProto,[
    (lit "next",params 0)]),
  (r.weakProto .map,[
    (lit "delete",params 1), (lit "get",params 1), (lit "getOrInsert",params 2),
    (lit "getOrInsertComputed",params 2), (lit "has",params 1), (lit "set",params 2)]),
  (r.weakProto .set,[
    (lit "add",params 1), (lit "delete",params 1), (lit "has",params 1)]),
  (r.arrayBufferConstructor,[
    (lit "isView",params 1)]),
  (r.arrayBufferProto,[
    (lit "resize",params 1), (lit "slice",params 2), (lit "transfer",params 0 1),
    (lit "transferToFixedLength",params 0 1)]),
  (r.sharedArrayBufferProto,[
    (lit "grow",params 1), (lit "slice",params 2)]),
  (r.dataViewProto,[
    (lit "getBigInt64",params 1 1), (lit "getBigUint64",params 1 1), (lit "getFloat16",params 1 1),
    (lit "getFloat32",params 1 1), (lit "getFloat64",params 1 1), (lit "getInt8",params 1),
    (lit "getInt16",params 1 1), (lit "getInt32",params 1 1), (lit "getUint8",params 1),
    (lit "getUint16",params 1 1), (lit "getUint32",params 1 1), (lit "setBigInt64",params 2 1),
    (lit "setBigUint64",params 2 1), (lit "setFloat16",params 2 1), (lit "setFloat32",params 2 1),
    (lit "setFloat64",params 2 1), (lit "setInt8",params 2), (lit "setInt16",params 2 1),
    (lit "setInt32",params 2 1), (lit "setUint8",params 2), (lit "setUint16",params 2 1),
    (lit "setUint32",params 2 1)]),
  (r.atomicsObject,[
    (lit "add",params 3), (lit "and",params 3), (lit "compareExchange",params 4),
    (lit "exchange",params 3), (lit "isLockFree",params 1), (lit "load",params 2),
    (lit "notify",params 3), (lit "or",params 3), (lit "pause",params 0), (lit "store",params 3),
    (lit "sub",params 3), (lit "wait",params 4), (lit "waitAsync",params 4), (lit "xor",params 3)]),
  (r.jsonObject,[
    (lit "isRawJSON",params 1), (lit "parse",params 1 1 (some 2)), (lit "rawJSON",params 1),
    (lit "stringify",params 1 2 (some 3))]),
  (r.weakProto .ref,[
    (lit "deref",params 0)]),
  (r.weakProto .registry,[
    (lit "register",params 2 1), (lit "unregister",params 1)]),
  (r.iteratorHelperProto,[
    (lit "next",params 0), (lit "return",params 0)]),
  (r.iteratorConstructor,[
    (lit "concat",variadic 0), (lit "from",params 1), (lit "zip",params 1 1),
    (lit "zipKeyed",params 1 1)]),
  (r.wrapForValidIteratorProto,[
    (lit "next",params 0), (lit "return",params 0)]),
  (r.iteratorProto,[
    (lit "chunks",params 1), (lit "drop",params 1), (lit "every",params 1), (lit "filter",params 1),
    (lit "find",params 1), (lit "flatMap",params 1), (lit "forEach",params 1),
    (lit "includes",params 1 1), (lit "join",params 1), (lit "map",params 1),
    (lit "reduce",params 1 1), (lit "some",params 1), (lit "take",params 1),
    (lit "toArray",params 0), (lit "windows",params 1 1)]),
  (r.asyncFromSyncIteratorProto,[
    (lit "next",params 0 1), (lit "return",params 0 1), (lit "throw",params 0 1)]),
  (r.disposableProto false,[
    (lit "adopt",params 2), (lit "defer",params 1), (lit "dispose",params 0), (lit "move",params 0),
    (lit "use",params 1)]),
  (r.disposableProto true,[
    (lit "adopt",params 2), (lit "defer",params 1), (lit "disposeAsync",params 0),
    (lit "move",params 0), (lit "use",params 1)]),
  (r.promiseConstructor,[
    (lit "all",params 1), (lit "allSettled",params 1), (lit "any",params 1), (lit "race",params 1),
    (lit "reject",params 1), (lit "resolve",params 1), (lit "try",variadic 1),
    (lit "withResolvers",params 0)]),
  (r.promiseProto,[
    (lit "catch",params 1), (lit "finally",params 1), (lit "then",params 2)]),
  (r.generatorProto false,[
    (lit "next",params 1), (lit "return",params 1), (lit "throw",params 1)]),
  (r.generatorProto true,[
    (lit "next",params 1), (lit "return",params 1), (lit "throw",params 1)]),
  (r.reflectObject,[
    (lit "apply",params 3), (lit "construct",params 2 1), (lit "defineProperty",params 3),
    (lit "deleteProperty",params 2), (lit "get",params 2 1),
    (lit "getOwnPropertyDescriptor",params 2), (lit "getPrototypeOf",params 1),
    (lit "has",params 2), (lit "isExtensible",params 1), (lit "ownKeys",params 1),
    (lit "preventExtensions",params 1), (lit "set",params 3 1), (lit "setPrototypeOf",params 2)]),
  (r.proxyConstructor,[
    (lit "revocable",params 2)])]


structure Options where
  legacy : LegacyBuiltins := {}
  shared : SharedAccess := .concurrent
  protoAccessor : Bool := false
  getterSetters : Bool := false
  date : Bool := false
  weakRefConstructor : Bool := true

/-- Legacy names with independent functions. The three synonyms for
trimStart, trimEnd and toUTCString are covered by alias checks. -/
def additionalMethods (r : Realm) (opts : Options) : List (ObjectId × Methods) :=
  let enabled := fun (b : Bool) (args : Methods) => if r.browser || b then args else []
  [(r.objectProto,enabled opts.getterSetters [
    (lit "__defineGetter__",params 2), (lit "__defineSetter__",params 2),
    (lit "__lookupGetter__",params 1), (lit "__lookupSetter__",params 1)]),
   (r.stringProto,LegacyStringMethod.all.flatMap fun op =>
     enabled (opts.legacy.strings op) [(op.name,params op.arity)]),
   (r.regExpProto,enabled opts.legacy.compile [(lit "compile",params 2)]),
   (r.dateProto,enabled (opts.date || opts.legacy.getYear) [(lit "getYear",params 0)] ++
     enabled (opts.date || opts.legacy.setYear) [(lit "setYear",params 1)])]

/-- The getter's name is prefixed with "get " and the setter's with
"set ". The last field records whether the paired setter is specified. -/
structure AccessorSpec where
  owner : ObjectId
  property : Key
  raw : JSString
  setter : Bool := false

def accessors (r : Realm) (opts : Options) : List AccessorSpec :=
  let getters := fun (o : ObjectId) (names : List JSString) =>
    names.map fun s => AccessorSpec.mk o (.str s) s false
  let species := [r.regExpConstructor,r.arrayConstructor,r.typedArrayConstructor,
    r.mapConstructor,r.setConstructor,r.arrayBufferConstructor,r.sharedArrayBufferConstructor,
    r.promiseConstructor]
  (species.map fun o => ⟨o,.sym r.speciesSymbol,lit "[Symbol.species]",false⟩) ++
  getters r.symbolProto [lit "description"] ++
  getters r.regExpProto [lit "dotAll",lit "flags",lit "global",lit "hasIndices",lit "ignoreCase",
    lit "multiline",lit "source",lit "sticky",lit "unicode",lit "unicodeSets"] ++
  getters r.typedArrayProto [lit "buffer",lit "byteLength",lit "byteOffset",lit "length"] ++
  getters r.mapProto [lit "size"] ++ getters r.setProto [lit "size"] ++
  getters r.arrayBufferProto [lit "byteLength",lit "detached",lit "maxByteLength",lit "resizable"] ++
  getters r.sharedArrayBufferProto [lit "byteLength",lit "growable",lit "maxByteLength"] ++
  getters r.dataViewProto [lit "buffer",lit "byteLength",lit "byteOffset"] ++
  getters (r.disposableProto false) [lit "disposed"] ++
  getters (r.disposableProto true) [lit "disposed"] ++
  [⟨r.typedArrayProto,.sym r.tagSymbol,lit "[Symbol.toStringTag]",false⟩,
   ⟨r.iteratorProto,key "constructor",lit "constructor",true⟩,
   ⟨r.iteratorProto,.sym r.tagSymbol,lit "[Symbol.toStringTag]",true⟩] ++
  (if r.browser || opts.protoAccessor then
    [⟨r.objectProto,key "__proto__",lit "__proto__",true⟩] else [])

def symbolMethods (r : Realm) : List (ObjectId × SymbolId × JSString × Nat) := [
  (r.functionProto,r.hasInstanceSymbol,lit "[Symbol.hasInstance]",1),
  (r.symbolProto,r.options.toPrimitiveSymbol,lit "[Symbol.toPrimitive]",1),
  (r.dateProto,r.options.toPrimitiveSymbol,lit "[Symbol.toPrimitive]",1),
  (r.stringProto,r.iteratorSymbol,lit "[Symbol.iterator]",0),
  (r.regExpProto,r.matchSymbol,lit "[Symbol.match]",1),
  (r.regExpProto,r.matchAllSymbol,lit "[Symbol.matchAll]",1),
  (r.regExpProto,r.replaceSymbol,lit "[Symbol.replace]",2),
  (r.regExpProto,r.searchSymbol,lit "[Symbol.search]",1),
  (r.regExpProto,r.splitSymbol,lit "[Symbol.split]",2),
  (r.iteratorProto,r.disposeSymbol,lit "[Symbol.dispose]",0),
  (r.iteratorProto,r.iteratorSymbol,lit "[Symbol.iterator]",0),
  (r.asyncIteratorProto,r.asyncDisposeSymbol,lit "[Symbol.asyncDispose]",0),
  (r.asyncIteratorProto,r.asyncIteratorSymbol,lit "[Symbol.asyncIterator]",0)]

/-- Initial aliases share the underlying object and do not rename it. -/
def aliases (r : Realm) (opts : Options) : List (ObjectId × Key × ObjectId × Key) :=
  [(r.typedArrayProto,toStringKey,r.arrayProto,toStringKey),
   (r.arrayProto,.sym r.iteratorSymbol,r.arrayProto,key "values"),
   (r.typedArrayProto,.sym r.iteratorSymbol,r.typedArrayProto,key "values"),
   (r.mapProto,.sym r.iteratorSymbol,r.mapProto,key "entries"),
   (r.setProto,.sym r.iteratorSymbol,r.setProto,key "values"),
   (r.setProto,key "keys",r.setProto,key "values"),
   (r.disposableProto true,.sym r.asyncDisposeSymbol,r.disposableProto true,key "disposeAsync"),
   (r.disposableProto false,.sym r.disposeSymbol,r.disposableProto false,key "dispose")] ++
  (if r.browser || opts.legacy.trimLeft then
    [(r.stringProto,key "trimLeft",r.stringProto,key "trimStart")] else []) ++
  (if r.browser || opts.legacy.trimRight then
    [(r.stringProto,key "trimRight",r.stringProto,key "trimEnd")] else []) ++
  (if r.browser || opts.date || opts.legacy.toGMTString then
    [(r.dateProto,key "toGMTString",r.dateProto,key "toUTCString")] else [])

end Ecma262.Runtime.StandardObjects

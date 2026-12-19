module

public import Ecma262.Runtime.Descriptor

@[expose] public section

namespace Ecma262.Runtime

/-- Table of well-known intrinsic objects. Dotted references use their
initial property values, independently of later script mutations. -/
inductive Intrinsic where
  | AggregateError
  | Array
  | ArrayBuffer
  | ArrayIteratorPrototype
  | AsyncDisposableStack
  | AsyncFromSyncIteratorPrototype
  | AsyncFunction
  | AsyncGeneratorFunction
  | AsyncGeneratorPrototype
  | AsyncIteratorPrototype
  | Atomics
  | BigInt
  | BigInt64Array
  | BigUint64Array
  | Boolean
  | DataView
  | Date
  | decodeURI
  | decodeURIComponent
  | DisposableStack
  | encodeURI
  | encodeURIComponent
  | Error
  | eval
  | EvalError
  | FinalizationRegistry
  | Float16Array
  | Float32Array
  | Float64Array
  | ForInIteratorPrototype
  | Function
  | GeneratorFunction
  | GeneratorPrototype
  | Int8Array
  | Int16Array
  | Int32Array
  | isFinite
  | isNaN
  | Iterator
  | IteratorHelperPrototype
  | JSON
  | Map
  | MapIteratorPrototype
  | Math
  | Number
  | Object
  | parseFloat
  | parseInt
  | Promise
  | Proxy
  | RangeError
  | ReferenceError
  | Reflect
  | RegExp
  | RegExpStringIteratorPrototype
  | Set
  | SetIteratorPrototype
  | SharedArrayBuffer
  | String
  | StringIteratorPrototype
  | SuppressedError
  | Symbol
  | SyntaxError
  | ThrowTypeError
  | TypedArray
  | TypeError
  | Uint8Array
  | Uint8ClampedArray
  | Uint16Array
  | Uint32Array
  | URIError
  | WeakMap
  | WeakRef
  | WeakSet
  | WrapForValidIteratorPrototype
  deriving DecidableEq, Repr

namespace Intrinsic

def all : List Intrinsic := [
  .AggregateError, .Array, .ArrayBuffer, .ArrayIteratorPrototype,
  .AsyncDisposableStack, .AsyncFromSyncIteratorPrototype, .AsyncFunction, .AsyncGeneratorFunction,
  .AsyncGeneratorPrototype, .AsyncIteratorPrototype, .Atomics, .BigInt,
  .BigInt64Array, .BigUint64Array, .Boolean, .DataView,
  .Date, .decodeURI, .decodeURIComponent, .DisposableStack,
  .encodeURI, .encodeURIComponent, .Error, .eval,
  .EvalError, .FinalizationRegistry, .Float16Array, .Float32Array,
  .Float64Array, .ForInIteratorPrototype, .Function, .GeneratorFunction,
  .GeneratorPrototype, .Int8Array, .Int16Array, .Int32Array,
  .isFinite, .isNaN, .Iterator, .IteratorHelperPrototype,
  .JSON, .Map, .MapIteratorPrototype, .Math,
  .Number, .Object, .parseFloat, .parseInt,
  .Promise, .Proxy, .RangeError, .ReferenceError,
  .Reflect, .RegExp, .RegExpStringIteratorPrototype, .Set,
  .SetIteratorPrototype, .SharedArrayBuffer, .String, .StringIteratorPrototype,
  .SuppressedError, .Symbol, .SyntaxError, .ThrowTypeError,
  .TypedArray, .TypeError, .Uint8Array, .Uint8ClampedArray,
  .Uint16Array, .Uint32Array, .URIError, .WeakMap,
  .WeakRef, .WeakSet, .WrapForValidIteratorPrototype]

def name : Intrinsic → _root_.String
  | .AggregateError => "AggregateError"
  | .Array => "Array"
  | .ArrayBuffer => "ArrayBuffer"
  | .ArrayIteratorPrototype => "ArrayIteratorPrototype"
  | .AsyncDisposableStack => "AsyncDisposableStack"
  | .AsyncFromSyncIteratorPrototype => "AsyncFromSyncIteratorPrototype"
  | .AsyncFunction => "AsyncFunction"
  | .AsyncGeneratorFunction => "AsyncGeneratorFunction"
  | .AsyncGeneratorPrototype => "AsyncGeneratorPrototype"
  | .AsyncIteratorPrototype => "AsyncIteratorPrototype"
  | .Atomics => "Atomics"
  | .BigInt => "BigInt"
  | .BigInt64Array => "BigInt64Array"
  | .BigUint64Array => "BigUint64Array"
  | .Boolean => "Boolean"
  | .DataView => "DataView"
  | .Date => "Date"
  | .decodeURI => "decodeURI"
  | .decodeURIComponent => "decodeURIComponent"
  | .DisposableStack => "DisposableStack"
  | .encodeURI => "encodeURI"
  | .encodeURIComponent => "encodeURIComponent"
  | .Error => "Error"
  | .eval => "eval"
  | .EvalError => "EvalError"
  | .FinalizationRegistry => "FinalizationRegistry"
  | .Float16Array => "Float16Array"
  | .Float32Array => "Float32Array"
  | .Float64Array => "Float64Array"
  | .ForInIteratorPrototype => "ForInIteratorPrototype"
  | .Function => "Function"
  | .GeneratorFunction => "GeneratorFunction"
  | .GeneratorPrototype => "GeneratorPrototype"
  | .Int8Array => "Int8Array"
  | .Int16Array => "Int16Array"
  | .Int32Array => "Int32Array"
  | .isFinite => "isFinite"
  | .isNaN => "isNaN"
  | .Iterator => "Iterator"
  | .IteratorHelperPrototype => "IteratorHelperPrototype"
  | .JSON => "JSON"
  | .Map => "Map"
  | .MapIteratorPrototype => "MapIteratorPrototype"
  | .Math => "Math"
  | .Number => "Number"
  | .Object => "Object"
  | .parseFloat => "parseFloat"
  | .parseInt => "parseInt"
  | .Promise => "Promise"
  | .Proxy => "Proxy"
  | .RangeError => "RangeError"
  | .ReferenceError => "ReferenceError"
  | .Reflect => "Reflect"
  | .RegExp => "RegExp"
  | .RegExpStringIteratorPrototype => "RegExpStringIteratorPrototype"
  | .Set => "Set"
  | .SetIteratorPrototype => "SetIteratorPrototype"
  | .SharedArrayBuffer => "SharedArrayBuffer"
  | .String => "String"
  | .StringIteratorPrototype => "StringIteratorPrototype"
  | .SuppressedError => "SuppressedError"
  | .Symbol => "Symbol"
  | .SyntaxError => "SyntaxError"
  | .ThrowTypeError => "ThrowTypeError"
  | .TypedArray => "TypedArray"
  | .TypeError => "TypeError"
  | .Uint8Array => "Uint8Array"
  | .Uint8ClampedArray => "Uint8ClampedArray"
  | .Uint16Array => "Uint16Array"
  | .Uint32Array => "Uint32Array"
  | .URIError => "URIError"
  | .WeakMap => "WeakMap"
  | .WeakRef => "WeakRef"
  | .WeakSet => "WeakSet"
  | .WrapForValidIteratorPrototype => "WrapForValidIteratorPrototype"

def get (r : Realm) : Intrinsic → ObjectId
  | .AggregateError => r.errorConstructor .aggregate
  | .Array => r.arrayConstructor
  | .ArrayBuffer => r.arrayBufferConstructor
  | .ArrayIteratorPrototype => r.arrayIteratorProto
  | .AsyncDisposableStack => r.disposableConstructor true
  | .AsyncFromSyncIteratorPrototype => r.asyncFromSyncIteratorProto
  | .AsyncFunction => r.asyncFunctionConstructor
  | .AsyncGeneratorFunction => r.generatorFunctionConstructor true
  | .AsyncGeneratorPrototype => r.generatorProto true
  | .AsyncIteratorPrototype => r.asyncIteratorProto
  | .Atomics => r.atomicsObject
  | .BigInt => r.bigintConstructor
  | .BigInt64Array => r.typedConstructor .i64
  | .BigUint64Array => r.typedConstructor .u64
  | .Boolean => r.booleanConstructor
  | .DataView => r.dataViewConstructor
  | .Date => r.dateConstructor
  | .decodeURI => r.globalFunction .decodeURI
  | .decodeURIComponent => r.globalFunction .decodeURIComponent
  | .DisposableStack => r.disposableConstructor false
  | .encodeURI => r.globalFunction .encodeURI
  | .encodeURIComponent => r.globalFunction .encodeURIComponent
  | .Error => r.errorConstructor .base
  | .eval => r.evalFunction
  | .EvalError => r.errorConstructor .eval
  | .FinalizationRegistry => r.weakConstructor .registry
  | .Float16Array => r.typedConstructor (.float .binary16)
  | .Float32Array => r.typedConstructor (.float .binary32)
  | .Float64Array => r.typedConstructor (.float .binary64)
  | .ForInIteratorPrototype => r.forInIteratorProto
  | .Function => r.functionConstructor
  | .GeneratorFunction => r.generatorFunctionConstructor false
  | .GeneratorPrototype => r.generatorProto false
  | .Int8Array => r.typedConstructor .i8
  | .Int16Array => r.typedConstructor .i16
  | .Int32Array => r.typedConstructor .i32
  | .isFinite => r.globalFunction .isFinite
  | .isNaN => r.globalFunction .isNaN
  | .Iterator => r.iteratorConstructor
  | .IteratorHelperPrototype => r.iteratorHelperProto
  | .JSON => r.jsonObject
  | .Map => r.mapConstructor
  | .MapIteratorPrototype => r.mapIteratorProto
  | .Math => r.mathObject
  | .Number => r.numberConstructor
  | .Object => r.objectConstructor
  | .parseFloat => r.globalFunction .parseFloat
  | .parseInt => r.globalFunction .parseInt
  | .Promise => r.promiseConstructor
  | .Proxy => r.proxyConstructor
  | .RangeError => r.errorConstructor (.native .rangeError)
  | .ReferenceError => r.errorConstructor (.native .referenceError)
  | .Reflect => r.reflectObject
  | .RegExp => r.regExpConstructor
  | .RegExpStringIteratorPrototype => r.regExpStringIteratorProto
  | .Set => r.setConstructor
  | .SetIteratorPrototype => r.setIteratorProto
  | .SharedArrayBuffer => r.sharedArrayBufferConstructor
  | .String => r.stringConstructor
  | .StringIteratorPrototype => r.stringIteratorProto
  | .SuppressedError => r.errorConstructor .suppressed
  | .Symbol => r.symbolConstructor
  | .SyntaxError => r.errorConstructor (.native .syntaxError)
  | .ThrowTypeError => r.throwTypeError
  | .TypedArray => r.typedArrayConstructor
  | .TypeError => r.errorConstructor (.native .typeError)
  | .Uint8Array => r.typedConstructor .u8
  | .Uint8ClampedArray => r.typedConstructor .clamped
  | .Uint16Array => r.typedConstructor .u16
  | .Uint32Array => r.typedConstructor .u32
  | .URIError => r.errorConstructor (.native .uriError)
  | .WeakMap => r.weakConstructor .map
  | .WeakRef => r.weakConstructor .ref
  | .WeakSet => r.weakConstructor .set
  | .WrapForValidIteratorPrototype => r.wrapForValidIteratorProto

def constructors : List Intrinsic := [
  .AggregateError, .Array, .ArrayBuffer, .AsyncDisposableStack,
  .BigInt, .BigInt64Array, .BigUint64Array, .Boolean,
  .DataView, .Date, .DisposableStack, .Error,
  .EvalError, .FinalizationRegistry, .Float16Array, .Float32Array,
  .Float64Array, .Function, .Int8Array, .Int16Array,
  .Int32Array, .Iterator, .Map, .Number,
  .Object, .Promise, .Proxy, .RangeError,
  .ReferenceError, .RegExp, .Set, .SharedArrayBuffer,
  .String, .SuppressedError, .Symbol, .SyntaxError,
  .TypeError, .Uint8Array, .Uint8ClampedArray, .Uint16Array,
  .Uint32Array, .URIError, .WeakMap, .WeakRef,
  .WeakSet]

def functions : List Intrinsic := [
  .eval, .isFinite, .isNaN, .parseFloat,
  .parseInt, .decodeURI, .decodeURIComponent, .encodeURI,
  .encodeURIComponent]

def others : List Intrinsic := [
  .Atomics, .JSON, .Math, .Reflect]

def globals := functions ++ constructors ++ others

def binding (r : Realm) (i : Intrinsic) : JSString × ObjectId :=
  (lit i.name (by cases i <;> decide), i.get r)

def globalName (i : Intrinsic) : Option JSString :=
  if globals.contains i then some (lit i.name (by cases i <;> decide)) else none

def WellFormed (r : Realm) (h : Heap) : Prop :=
  (∀ i j, get r i = get r j → i = j) ∧
  ∀ i, (h.objects (get r i)).isSome = true

end Intrinsic
end Ecma262.Runtime

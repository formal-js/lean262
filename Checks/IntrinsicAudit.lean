import Ecma262.Runtime.Intrinsics

namespace Checks.IntrinsicAudit
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

def metadata (v : Value) : Property := ⟨.data v false,false,true⟩

/-- The observable heap after the four writes for one built-in function:
allocation, length definition, [[InitialName]] and name definition. -/
def functionHeap (h : Heap) (fn : ObjectId) (r : Realm) (op : Builtin)
    (parent : ObjectId) (n : Nat) (name : JSString) : Heap :=
  let c := builtinCell r op (some parent)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt n)))}
  let named := {lengthCell with initialName := some name}
  let result := {named with base := named.base.put (key "name") (metadata (.string name))}
  (((h.set fn c).set fn lengthCell).set fn named).set fn result

/-- Exercise both ordinary [[DefineOwnProperty]] calls through the actual
dispatch, without a host hook or an existing execution context. -/
theorem installFunction_run (h : Heap) (fn : ObjectId) (r : Realm) (op : Builtin)
    (parent : ObjectId) (n : Nat) (name : JSString) (fresh : h.objects fn = none) :
    Runs (runtimeDispatch r) h (installFunction r fn op parent n name)
      (functionHeap h fn r op parent n name) (.ok ()) := by
  let c := builtinCell r op (some parent)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt n)))}
  let named := {lengthCell with initialName := some name}
  let result := {named with base := named.base.put (key "name") (metadata (.string name))}
  let h₁ := h.set fn c
  let h₂ := h₁.set fn lengthCell
  let h₃ := h₂.set fn named
  have start : h₁.objects fn = some c := h.get_set _ _
  have afterLength : h₂.objects fn = some lengthCell := h₁.get_set _ _
  have afterName : h₃.objects fn = some named := h₂.get_set _ _
  refine .step (.intrinsic fresh) ?_
  refine .step (.invoke start (body := saveChange fn c (true,lengthCell.base))
    rfl (.step (.write start) .done)) ?_
  refine .step (.read afterLength) (.step (.write afterLength) ?_)
  refine .step (.invoke afterName (body := saveChange fn named (true,result.base))
    rfl (.step (.write afterName) .done)) .done

theorem installFunction_metadata (h : Heap) (fn : ObjectId) (r : Realm) (op : Builtin)
    (parent : ObjectId) (n : Nat) (name : JSString) :
    ∃ c, (functionHeap h fn r op parent n name).objects fn = some c ∧
      c.base.prototype = some parent ∧ c.base.extensible = true ∧
      c.realm = some r ∧ c.initialName = some name ∧
      c.callable = true ∧ c.constructor = op.constructible ∧
      c.base.order = [lengthKey,key "name"] ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt n))) ∧
      c.base.own (key "name") = some (metadata (.string name)) := by
  unfold functionHeap
  refine ⟨_, Heap.get_set _ _ _, ?_⟩
  repeat' first | constructor | rfl


/-- Species is a fresh getter with no setter on each constructor.
The function retains its realm and its prefixed name. The target can
already hold its prototype and all its static string members. -/
theorem installSpecies (h : Heap) (r : Realm) (getter ctor : ObjectId)
    (target : Cell) (op : Builtin)
    (fresh : h.objects getter = none)
    (found : h.objects ctor = some target)
    (kind : target.flavor = .builtin op)
    (ext : target.base.extensible = true)
    (absent : target.base.own (.sym r.speciesSymbol) = none) :
    let after := functionHeap h getter r .species r.functionProto 0 (lit "get [Symbol.species]")
    let prop : Property := ⟨.accessor (some getter) none,false,true⟩
    Runs (runtimeDispatch r) h
      (installAccessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species)
      (after.set ctor {target with base := target.base.put (.sym r.speciesSymbol) prop}) (.ok ()) := by
  let c := builtinCell r .species (some r.functionProto)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt 0)))}
  let named := {lengthCell with initialName := some (lit "get [Symbol.species]")}
  let result := {named with base := named.base.put (key "name") (metadata (.string (lit "get [Symbol.species]")))}
  let h₁ := h.set getter c
  let h₂ := h₁.set getter lengthCell
  let h₃ := h₂.set getter named
  let h₄ := h₃.set getter result
  let prop : Property := ⟨.accessor (some getter) none,false,true⟩
  have distinct : ctor ≠ getter := by intro eq; subst ctor; rw [fresh] at found; contradiction
  have start : h₁.objects getter = some c := h.get_set _ _
  have afterLength : h₂.objects getter = some lengthCell := h₁.get_set _ _
  have afterName : h₃.objects getter = some named := h₂.get_set _ _
  have live : h₄.objects ctor = some target := by
    simp only [h₄,h₃,h₂,h₁, Heap.get_other _ _ _ _ distinct,found]
  refine .step (.alloc fresh) ?_
  refine .step (.invoke start (body := saveChange getter c (true,lengthCell.base))
    rfl (.step (.write start) .done)) ?_
  refine .step (.string (by decide +kernel)) ?_
  refine .step (.read afterLength) (.step (.write afterLength) ?_)
  refine .step (.invoke afterName (body := saveChange getter named (true,result.base))
    rfl (.step (.write afterName) .done)) ?_
  refine .step (.invoke live
    (body := saveChange ctor target (true,target.base.put (.sym r.speciesSymbol) prop))
    ?_ (.step (.write live) .done)) .done
  simp only [runtimeDispatch,kind,builtinBody,ordinaryBody,Ordinary.defineOwnProperty,
    absent,Descriptor.validate,ext]
  rfl


/-- The shared aliasing sequence for %TypedArray%.prototype.toString,
%TypedArray%.prototype[Symbol.iterator] and both disposal symbols.
The source may equal the destination. Ordinary lookup returns the original
identity even if the prototype chain has a setter for the new property. -/
theorem methodAlias (r : Realm) (h : Heap) (source dest method : ObjectId)
    (sourceCell destCell : Cell) (original aliasKey : Key)
    (sourceLive : h.objects source = some sourceCell)
    (sourceKind : sourceCell.flavor = .ordinary ∨ sourceCell.flavor = .array)
    (sourceUntyped : sourceCell.typedArray = none)
    (owns : sourceCell.base.own original = some ⟨.data (.object method) true,false,true⟩)
    (destLive : h.objects dest = some destCell)
    (destKind : destCell.flavor = .ordinary)
    (destUntyped : destCell.typedArray = none)
    (ext : destCell.base.extensible = true) (absent : destCell.base.own aliasKey = none) :
    let prop : Property := ⟨.data (.object method) true,false,true⟩
    Runs (runtimeDispatch r) h
      (do installData dest aliasKey (← get source original))
      (h.set dest {destCell with base := destCell.base.put aliasKey prop}) (.ok ()) := by
  let prop : Property := ⟨.data (.object method) true,false,true⟩
  have own : Executes (runtimeDispatch r) h (.invoke source (.own original))
      h (.ok (some prop)) := by
    refine .invoke sourceLive (body := Program.done (some prop)) ?_ .done
    rcases sourceKind with k|k <;>
      simp [runtimeDispatch,k,sourceUntyped,objectDispatch,arrayBody,ordinaryBody,owns,prop]
  have found : Executes (runtimeDispatch r) h (.invoke source (.get original (.object source)))
      h (.ok (.object method)) := by
    refine .invoke sourceLive (body := ordinaryGet source original (.object source)) ?_
      (.step own .done)
    rcases sourceKind with k|k <;>
      simp [runtimeDispatch,k,sourceUntyped,objectDispatch,arrayBody,ordinaryBody]
  refine .step found (.step (.invoke destLive
    (body := saveChange dest destCell (true,destCell.base.put aliasKey prop))
    ?_ (.step (.write destLive) .done)) .done)
  simp only [runtimeDispatch,destKind,destUntyped,objectDispatch,ordinaryBody,Ordinary.defineOwnProperty,
    absent,Descriptor.validate,ext]
  rfl

/- Compare the initializer's method tables against the required parameters
in the pinned headings and their stated length overrides. Methods added
directly by the initializer are excluded here. The order of independent
tables (notably UTC and local Date methods) is immaterial. -/
def signatures (entries : List (JSString × Nat × α)) : List (JSString × Nat) :=
  entries.map fun (k,n,_) => (k,n)

theorem array_table :
    signatures arrayMethods =
    [(lit "at",1), (lit "concat",1), (lit "copyWithin",2), (lit "every",1),
      (lit "fill",1), (lit "filter",1), (lit "find",1), (lit "findIndex",1),
      (lit "findLast",1), (lit "findLastIndex",1), (lit "flat",0), (lit "flatMap",1),
      (lit "forEach",1), (lit "includes",1), (lit "indexOf",1), (lit "join",1),
      (lit "lastIndexOf",1), (lit "map",1), (lit "pop",0), (lit "push",1),
      (lit "reduce",1), (lit "reduceRight",1), (lit "reverse",0), (lit "shift",0),
      (lit "slice",2), (lit "some",1), (lit "splice",2), (lit "toLocaleString",0),
      (lit "toReversed",0), (lit "toSpliced",2), (lit "unshift",1), (lit "with",2)] := by
  decide +kernel

theorem typed_table :
    signatures typedMethods =
    [(lit "at",1), (lit "copyWithin",2), (lit "entries",0), (lit "every",1),
      (lit "fill",1), (lit "filter",1), (lit "find",1), (lit "findIndex",1),
      (lit "findLast",1), (lit "findLastIndex",1), (lit "forEach",1), (lit "includes",1),
      (lit "indexOf",1), (lit "join",1), (lit "keys",0), (lit "lastIndexOf",1),
      (lit "map",1), (lit "reduce",1), (lit "reduceRight",1), (lit "reverse",0),
      (lit "set",1), (lit "slice",2), (lit "some",1), (lit "subarray",2),
      (lit "toLocaleString",0), (lit "toReversed",0), (lit "values",0), (lit "with",2)] := by
  decide +kernel

theorem iterator_tables :
    List.Perm (signatures iteratorLazyMethods ++ signatures iteratorEagerMethods)
    [(lit "chunks",1), (lit "drop",1), (lit "every",1), (lit "filter",1),
      (lit "find",1), (lit "flatMap",1), (lit "forEach",1), (lit "includes",1),
      (lit "join",1), (lit "map",1), (lit "reduce",1), (lit "some",1),
      (lit "take",1), (lit "toArray",0), (lit "windows",1)] := by
  decide +kernel

theorem date_tables :
    List.Perm (signatures dateMethods ++ signatures localDateMethods ++
      signatures LocaleFormat.dateMethods ++ signatures legacyDateMethods)
    [(lit "getDate",0), (lit "getDay",0), (lit "getFullYear",0), (lit "getHours",0),
      (lit "getMilliseconds",0), (lit "getMinutes",0), (lit "getMonth",0), (lit "getSeconds",0),
      (lit "getTime",0), (lit "getTimezoneOffset",0), (lit "getUTCDate",0), (lit "getUTCDay",0),
      (lit "getUTCFullYear",0), (lit "getUTCHours",0), (lit "getUTCMilliseconds",0), (lit "getUTCMinutes",0),
      (lit "getUTCMonth",0), (lit "getUTCSeconds",0), (lit "setDate",1), (lit "setFullYear",3),
      (lit "setHours",4), (lit "setMilliseconds",1), (lit "setMinutes",3), (lit "setMonth",2),
      (lit "setSeconds",2), (lit "setTime",1), (lit "setUTCDate",1), (lit "setUTCFullYear",3),
      (lit "setUTCHours",4), (lit "setUTCMilliseconds",1), (lit "setUTCMinutes",3), (lit "setUTCMonth",2),
      (lit "setUTCSeconds",2), (lit "toDateString",0), (lit "toISOString",0), (lit "toJSON",1),
      (lit "toLocaleDateString",0), (lit "toLocaleString",0), (lit "toLocaleTimeString",0), (lit "toString",0),
      (lit "toTimeString",0), (lit "toUTCString",0), (lit "valueOf",0), (lit "getYear",0),
      (lit "setYear",1)] := by
  decide +kernel

theorem string_table :
    StringMethod.all.map (fun op => (op.name, op.arity)) ++
      LegacyStringMethod.all.map (fun op => (op.name, op.arity)) =
    [(lit "at",1), (lit "charAt",1), (lit "charCodeAt",1), (lit "codePointAt",1),
      (lit "concat",1), (lit "endsWith",1), (lit "includes",1), (lit "indexOf",1),
      (lit "isWellFormed",0), (lit "lastIndexOf",1), (lit "padEnd",1), (lit "padStart",1),
      (lit "repeat",1), (lit "replace",2), (lit "replaceAll",2), (lit "slice",2),
      (lit "split",2), (lit "startsWith",1), (lit "substring",2), (lit "toString",0),
      (lit "toWellFormed",0), (lit "trim",0), (lit "trimEnd",0), (lit "trimStart",0),
      (lit "valueOf",0), (lit "substr",2), (lit "anchor",1), (lit "big",0),
      (lit "blink",0), (lit "bold",0), (lit "fixed",0), (lit "fontcolor",1),
      (lit "fontsize",1), (lit "italics",0), (lit "link",1), (lit "small",0),
      (lit "strike",0), (lit "sub",0), (lit "sup",0)] := by
  decide +kernel

theorem string_static :
    StringStatic.all.map (fun op => (op.name, op.arity)) =
    [(lit "fromCharCode",1), (lit "fromCodePoint",1), (lit "raw",1)] := by
  decide +kernel

theorem dataView_table :
    DataViewMethod.methods.map (fun op => (op.name, op.arity)) =
    [(lit "getBigInt64",1), (lit "getBigUint64",1), (lit "getFloat16",1), (lit "getFloat32",1),
      (lit "getFloat64",1), (lit "getInt8",1), (lit "getInt16",1), (lit "getInt32",1),
      (lit "getUint8",1), (lit "getUint16",1), (lit "getUint32",1), (lit "setBigInt64",2),
      (lit "setBigUint64",2), (lit "setFloat16",2), (lit "setFloat32",2), (lit "setFloat64",2),
      (lit "setInt8",2), (lit "setInt16",2), (lit "setInt32",2), (lit "setUint8",2),
      (lit "setUint16",2), (lit "setUint32",2)] := by
  decide +kernel

theorem uint8_static :
    Uint8Method.staticMethods.map (fun op => (op.name, op.arity)) =
    [(lit "fromBase64",1), (lit "fromHex",1)] := by
  decide +kernel

theorem uint8_table :
    Uint8Method.methods.map (fun op => (op.name, op.arity)) =
    [(lit "setFromBase64",1), (lit "setFromHex",1), (lit "toBase64",0), (lit "toHex",0)] := by
  decide +kernel

theorem atomics_table :
    signatures atomicMethods =
    [(lit "add",3), (lit "and",3), (lit "compareExchange",4), (lit "exchange",3),
      (lit "isLockFree",1), (lit "load",2), (lit "or",3), (lit "pause",0),
      (lit "store",3), (lit "sub",3), (lit "xor",3)] := by
  decide +kernel

theorem promise_static :
    signatures promiseStaticMethods =
    [(lit "reject",1), (lit "resolve",1), (lit "try",1), (lit "withResolvers",0)] := by
  decide +kernel

theorem promise_table :
    signatures promiseProtoMethods =
    [(lit "catch",1), (lit "finally",1), (lit "then",2)] := by
  decide +kernel

theorem math_table :
    signatures mathMethods =
    [(lit "abs",1), (lit "acos",1), (lit "acosh",1), (lit "asin",1),
      (lit "asinh",1), (lit "atan",1), (lit "atanh",1), (lit "atan2",2),
      (lit "cbrt",1), (lit "ceil",1), (lit "clz32",1), (lit "cos",1),
      (lit "cosh",1), (lit "exp",1), (lit "expm1",1), (lit "floor",1),
      (lit "fround",1), (lit "f16round",1), (lit "hypot",2), (lit "imul",2),
      (lit "log",1), (lit "log1p",1), (lit "log10",1), (lit "log2",1),
      (lit "max",2), (lit "min",2), (lit "pow",2), (lit "round",1),
      (lit "sign",1), (lit "sin",1), (lit "sinh",1), (lit "sqrt",1),
      (lit "sumPrecise",1), (lit "tan",1), (lit "tanh",1), (lit "trunc",1)] := by
  decide +kernel

theorem weak_map :
    signatures (weakMethods .map) =
    [(lit "delete",1), (lit "get",1), (lit "getOrInsert",2), (lit "getOrInsertComputed",2),
      (lit "has",1), (lit "set",2)] := by
  decide +kernel

theorem weak_set :
    signatures (weakMethods .set) =
    [(lit "add",1), (lit "delete",1), (lit "has",1)] := by
  decide +kernel

theorem weak_ref :
    signatures (weakMethods .ref) =
    [(lit "deref",0)] := by
  decide +kernel

theorem weak_registry :
    signatures (weakMethods .registry) =
    [(lit "register",2), (lit "unregister",1)] := by
  decide +kernel

/-- Each of these operations triggers exactly one extra installation in
its enclosing loop, including value/iterator and constructor aliases. -/
theorem array_anchors :
    (arrayMethods.map fun x => x.2.2).filter
        ([ArrayMethod.copyWithin,.every,.lastIndexOf,.splice,.toSpliced,.unshift,.replaceAt].contains ·)
      = [.copyWithin,.every,.lastIndexOf,.splice,.toSpliced,.unshift,.replaceAt] := by decide +kernel

theorem typed_anchors :
    (typedMethods.map fun x => x.2.2).filter
        ([TypedMethod.copyWithin,.map,.subarray,.values].contains ·)
      = [.copyWithin,.map,.subarray,.values] := by decide +kernel

theorem string_anchors :
    StringMethod.all.filter
      ([StringMethod.endsWith,.padEnd,.slice,.toString,.toWellFormed,.trimEnd,.trimStart].contains ·)
      = [.endsWith,.padEnd,.slice,.toString,.toWellFormed,.trimEnd,.trimStart] := by decide +kernel

end Checks.IntrinsicAudit

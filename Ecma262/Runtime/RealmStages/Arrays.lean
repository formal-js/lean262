module

public import Ecma262.Runtime.RealmStages.Actions

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open Segment
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem bind_congr_tail {p : Program α} {k g : α → Program β}
    (h : ∀ a, k a = g a) : Program.bind p k = Program.bind p g :=
  congrArg (Program.bind p) (funext h)

theorem bind_congr_head {p q : Program α} {k : α → Program β}
    (h : p = q) : Program.bind p k = Program.bind q k :=
  congrArg (fun p => Program.bind p k) h

theorem loop_congr {xs : List α} {start : β} {f g : α → β → Program (ForInStep β)}
    (h : ∀ a b, f a b = g a b) : forIn xs start f = forIn xs start g :=
  congrArg (forIn xs start) (funext (fun a => funext (h a)))

/-- Project the certified interpreter through the monadic structure of
the actual installer, including loops and conditional branches. -/
macro "project_installer" "[" ids:ident,* "]" : tactic =>
  `(tactic| simp only [$[$ids:ident],*,bind_program,pure_program,loop_program,ite_program,
    intrinsic,named,put,accessor,tag,single_program,Step.action,Entry.action,methods_program,
    make_program,lookup_program,newObject_program,enumerated_program,installTag,bind_eq])

def arrayUnscopablesPart (r : Realm) : Segment r Unit := do
  let table ← newObject r none
  for name in [lit "at",lit "copyWithin",lit "entries",lit "fill",lit "find",lit "findIndex",
               lit "findLast",lit "findLastIndex",lit "flat",lit "flatMap",lit "includes",
               lit "keys",lit "toReversed",lit "toSorted",lit "toSpliced",lit "values"] do
    enumerated r table (.str name) (.boolean true)
  put r r.arrayProto (.sym r.unscopablesSymbol) (.object table) false true

theorem arrayUnscopablesPart_eq (r : Realm) :
    (arrayUnscopablesPart r).program = installArrayUnscopables r := by
  project_installer [arrayUnscopablesPart,installArrayUnscopables]

def arrayPart (r : Realm) : Segment r Unit := do
  let p := r.arrayProto
  named r r.arrayConstructor .arrayCtor r.functionProto 1 (lit "Array")
  intrinsic r p {base := arrayBase (some r.objectProto) 0,flavor := .array}
  named r r.arrayValues (.arrayIter .value) r.functionProto 0 (lit "values")
  methods r r.arrayConstructor [
    (lit "from",1,.arrayFrom),(lit "fromAsync",1,.arrayFromAsync),(lit "isArray",1,.arrayIsArray),(lit "of",0,.arrayOf)]
  put r r.arrayConstructor (key "prototype") (.object p) false false
  accessor r r.arrayConstructor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,op) in arrayMethods do
    match op with
    | .copyWithin => put r p (key "constructor") (.object r.arrayConstructor)
    | .every => methods r p [(lit "entries",0,.arrayIter .pair)]
    | .lastIndexOf => methods r p [(lit "keys",0,.arrayIter .key)]
    | .splice => methods r p [(lit "sort",1,.sort false false)]
    | .toSpliced => methods r p [(lit "toSorted",1,.sort false true)]
    | .unshift => methods r p [(lit "toString",0,.arrayToString)]
    | .replaceAt => put r p (key "values") (.object r.arrayValues)
    | _ => pure ()
    methods r p [(name,len,.array op)]
  put r p (.sym r.iteratorSymbol) (.object r.arrayValues)
  arrayUnscopablesPart r
  methods r r.arrayIteratorProto [(lit "next",0,.arrayNext)]
  tag r r.arrayIteratorProto (lit "Array Iterator")

theorem arrayPart_eq (r : Realm) :
    (arrayPart r).program = installArray r := by
  project_installer [arrayPart,installArray,arrayUnscopablesPart_eq]
  iterate 6 refine bind_congr_tail (fun _ => ?_)
  refine bind_congr_head (loop_congr ?_)
  rintro ⟨name,n,op⟩ _
  cases op <;> simp only [bind_program,pure_program,single_program,Step.action,methods_program]

def arrayBufferPart (r : Realm) (shared : Bool) : Segment r Unit := do
  let ctor := if shared then r.sharedArrayBufferConstructor else r.arrayBufferConstructor
  let proto := if shared then r.sharedArrayBufferProto else r.arrayBufferProto
  let name := if shared then lit "SharedArrayBuffer" else lit "ArrayBuffer"
  named r ctor (.arrayBufferCtor shared) r.functionProto 1 name
  intrinsic r proto {base := Ordinary.create (some r.objectProto)}
  unless shared do methods r ctor [(lit "isView",1,.arrayBuffer .isView)]
  put r ctor (key "prototype") (.object proto) false false
  accessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (label,arity,op) in arrayBufferProperties shared do
    match arity with
    | some n => methods r proto [(label,n,.arrayBuffer op)]
    | none => accessor r proto (.str label) label (.arrayBuffer op)
    if op = .byteLength shared then put r proto (key "constructor") (.object ctor)
  tag r proto name

theorem arrayBufferPart_eq (r : Realm) (shared : Bool) :
    (arrayBufferPart r shared).program = installArrayBuffer r shared := by
  project_installer [arrayBufferPart,installArrayBuffer]
  iterate 2 refine bind_congr_tail (fun _ => ?_)
  split
  · iterate 2 refine bind_congr_tail (fun _ => ?_)
    refine bind_congr_head (loop_congr ?_)
    rintro ⟨name,n,op⟩ _
    cases n <;> project_installer [bind_eq]
  · iterate 3 refine bind_congr_tail (fun _ => ?_)
    refine bind_congr_head (loop_congr ?_)
    rintro ⟨name,n,op⟩ _
    cases n <;> project_installer [bind_eq]

def dataViewPart (r : Realm) : Segment r Unit := do
  let ctor := r.dataViewConstructor
  let proto := r.dataViewProto
  named r ctor .dataViewCtor r.functionProto 1 (lit "DataView")
  intrinsic r proto {base := Ordinary.create (some r.objectProto)}
  put r ctor (key "prototype") (.object proto) false false
  for op in DataViewMethod.getters do
    accessor r proto (.str op.name) op.name (.dataView op)
  put r proto (key "constructor") (.object ctor)
  for op in DataViewMethod.methods do
    methods r proto [(op.name,op.arity,.dataView op)]
  tag r proto (lit "DataView")

theorem dataViewPart_eq (r : Realm) :
    (dataViewPart r).program = installDataView r := by
  project_installer [dataViewPart,installDataView]

def typedConstructorPart (r : Realm) (t : Buffer.Element) : Segment r Unit := do
  let ctor := r.typedConstructor t
  let proto := r.typedProto t
  named r ctor (.typedArrayCtor (some t)) r.typedArrayConstructor 3 (typedArrayName t)
  intrinsic r proto {base := Ordinary.create (some r.typedArrayProto)}
  let bytes := Value.number (Number.ofInt t.size)
  put r ctor (key "BYTES_PER_ELEMENT") bytes false false
  put r ctor (key "prototype") (.object proto) false false
  put r proto (key "BYTES_PER_ELEMENT") bytes false false
  put r proto (key "constructor") (.object ctor)
  if t = .u8 then
    for op in Uint8Method.staticMethods do methods r ctor [(op.name,op.arity,.uint8 op)]
    for op in Uint8Method.methods do methods r proto [(op.name,op.arity,.uint8 op)]

theorem typedConstructorPart_eq (r : Realm) (t : Buffer.Element) :
    (typedConstructorPart r t).program = installTypedConstructor r t := by
  project_installer [typedConstructorPart,installTypedConstructor]

def typedArraysPart (r : Realm) : Segment r Unit := do
  let ctor := r.typedArrayConstructor
  let proto := r.typedArrayProto
  named r ctor (.typedArrayCtor none) r.functionProto 0 (lit "TypedArray")
  intrinsic r proto {base := Ordinary.create (some r.objectProto)}
  for (name,len,m) in typedStaticMethods do methods r ctor [(name,len,.typedMethod m)]
  put r ctor (key "prototype") (.object proto) false false
  accessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,m) in typedMethods do
    match m with
    | .copyWithin =>
      for (label,op) in typedGetters do
        unless op = .length do accessor r proto (.str label) label (.typedMethod op)
      put r proto (key "constructor") (.object ctor)
    | .map => accessor r proto lengthKey (lit "length") (.typedMethod .length)
    | .subarray => methods r proto [(lit "sort",1,.sort true false)]
    | .values =>
      methods r proto [(lit "toSorted",1,.sort true true)]
      put r proto toStringKey (← lookup r r.arrayProto toStringKey)
    | _ => pure ()
    methods r proto [(name,len,.typedMethod m)]
  put r proto (.sym r.iteratorSymbol) (← lookup r proto (key "values"))
  accessor r proto (.sym r.tagSymbol) (lit "[Symbol.toStringTag]") (.typedMethod .tag)
  for t in Buffer.Element.all do typedConstructorPart r t

theorem typedArraysPart_eq (r : Realm) :
    (typedArraysPart r).program = installTypedArrays r := by
  project_installer [typedArraysPart,installTypedArrays,typedConstructorPart_eq]
  iterate 5 refine bind_congr_tail (fun _ => ?_)
  refine bind_congr_head (loop_congr ?_)
  rintro ⟨name,n,op⟩ _
  cases op <;> project_installer [bind_eq]

def atomicsPart (r : Realm) : Segment r Unit := do
  intrinsic r r.atomicsObject {base := Ordinary.create (some r.objectProto)}
  for (name,len,op) in atomicMethods do
    if op == .or then methods r r.atomicsObject [(lit "notify",3,.atomicNotify)]
    if op == .xor then methods r r.atomicsObject [(lit "wait",4,.atomicWait false),(lit "waitAsync",4,.atomicWait true)]
    methods r r.atomicsObject [(name,len,.atomics op)]
  tag r r.atomicsObject (lit "Atomics")

theorem atomicsPart_eq (r : Realm) :
    (atomicsPart r).program = installAtomics r := by
  project_installer [atomicsPart,installAtomics]

end Ecma262.Runtime.RealmStages

module

public import Ecma262.Runtime.StandardConstructors.Generic.Complete

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}


/-- Factor the code, arity and name inputs out of installArray,
keeping its interleaved property order and shared values function. -/
abbrev Row := JSString × Nat × Builtin

structure Inputs where
  table : List (JSString × Nat × ArrayMethod)
  entries : Row
  keys : Row
  sort : Row
  toSorted : Row
  toString : Row
  values : Row

def Inputs.rows (s : Inputs) : List Row :=
  (s.table.map fun m => (m.1,m.2.1,.array m.2.2)) ++
    [s.entries,s.keys,s.sort,s.toSorted,s.toString,s.values]

def Inputs.install (s : Inputs) (r : Realm) : Program Unit := do
  let p := r.arrayProto
  installFunction r r.arrayConstructor .arrayCtor r.functionProto 1 (lit "Array")
  Program.issue (.newIntrinsic p {base := arrayBase (some r.objectProto) 0,flavor := .array})
  installFunction r r.arrayValues s.values.2.2 r.functionProto s.values.2.1 s.values.1
  installMethods r r.arrayConstructor [
    (lit "from",1,.arrayFrom),(lit "fromAsync",1,.arrayFromAsync),(lit "isArray",1,.arrayIsArray),(lit "of",0,.arrayOf)]
  installData r.arrayConstructor (key "prototype") (.object p) false false
  installAccessor r r.arrayConstructor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  for (name,len,op) in s.table do
    match op with
    | .copyWithin => installData p (key "constructor") (.object r.arrayConstructor)
    | .every => installMethods r p [s.entries]
    | .lastIndexOf => installMethods r p [s.keys]
    | .splice => installMethods r p [s.sort]
    | .toSpliced => installMethods r p [s.toSorted]
    | .unshift => installMethods r p [s.toString]
    | .replaceAt => installData p (.str s.values.1) (.object r.arrayValues)
    | _ => pure ()
    installMethods r p [(name,len,.array op)]
  installData p (.sym r.iteratorSymbol) (.object r.arrayValues)
  installArrayUnscopables r
  installMethods r r.arrayIteratorProto [(lit "next",0,.arrayNext)]
  installTag r r.arrayIteratorProto (lit "Array Iterator")

def inputs : Inputs := ⟨arrayMethods, (lit "entries",0,.arrayIter .pair), (lit "keys",0,.arrayIter .key),
  (lit "sort",1,.sort false false), (lit "toSorted",1,.sort false true),
  (lit "toString",0,.arrayToString), (lit "values",0,.arrayIter .value)⟩

/-- The catalog uses precisely the tags supplied to installArray.
The six insertion sites are all reached in a complete table traversal. -/
theorem installer (r : Realm) :
    inputs.install r = installArray r ∧ inputs.rows = catalog ∧
    ∀ i ∈ [ArrayMethod.every,.lastIndexOf,.splice,.toSpliced,.unshift,.replaceAt],
      i ∈ inputs.table.map (fun row => row.2.2) := by
  exact ⟨rfl,rfl,by decide +kernel⟩

theorem listed {m : JSString × Heading} (row : m ∈ headings) :
    ∃ op, (m.1,m.2.length,op) ∈ inputs.rows ∧ Supported op := by
  have member := all_headings.2.2 _ row
  obtain ⟨⟨name,len,op⟩,hit,eq⟩ := List.mem_map.mp member
  have eq' : (name,len) = (m.1,m.2.length) := eq
  cases Prod.mk.inj eq' with
  | intro same count =>
    subst name len
    exact ⟨op,hit,supported hit⟩


end Ecma262.Runtime.StandardConstructors.Generic

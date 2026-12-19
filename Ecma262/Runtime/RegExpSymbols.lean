module

public import Ecma262.Runtime.StringMethods
public import Ecma262.Runtime.RegExpExec

@[expose] public section

namespace Ecma262.Runtime
namespace RegExpSymbolFn

def string (r : Realm) (v : Value) := interpret (toJSString r.options v)

def flags (r : Realm) (obj : ObjectId) : Program JSString := do
  string r (← get obj (key "flags"))

def fullUnicode (flags : JSString) : Bool := flags.val.contains 117 || flags.val.contains 118

def matchedString (r : Realm) (result : ObjectId) : Program JSString := do
  string r (← get result (key "0"))

def readIndex (r : Realm) (regexp : ObjectId) : Program Number := do
  interpret (toLength r.options (← get regexp (key "lastIndex")))

def advanceEmpty (r : Realm) (regexp : ObjectId) (s : JSString) (unicode : Bool)
    (matched : JSString) : Program Unit := do
  if matched.val.isEmpty then
    let pos := (← readIndex r regexp).intForBits.toNat
    setLastIndex regexp (RegExp.advanceStringIndex s pos unicode)

/-- Result identities are retained through the entire matching phase. The
later replacement phase observes any mutations to those same objects. -/
def collect (r : Realm) (obj : ObjectId) (s : JSString) (global unicode : Bool) :
    Program (List ObjectId) := do
  if global then set obj (key "lastIndex") (.number .zero) true
  Program.repeatFrom [] fun rev => do
    let some result ← regExpExec r obj s | return .inr rev.reverse
    if !global then return .inr [result]
    advanceEmpty r obj s unicode (← matchedString r result)
    return .inl (result :: rev)

inductive Replacement where
  | template (text : JSString)
  | callback (fn : Value)

def prepareReplacement (r : Realm) (v : Value) : Program Replacement := do
  if ← isCallable v then return .callback v
  return .template (← string r v)

def getCaptures (r : Realm) (result : ObjectId) (count : Nat) : Program (List (Option JSString)) := do
  let mut rev := []
  for i in [:count] do
    let v ← get result (← indexKey (i+1))
    if v = .undefined then rev := none :: rev
    else rev := some (← string r v) :: rev
  return rev.reverse

def callbackArgs (matched s : JSString) (pos : Nat) (captures : List (Option JSString))
    (groups : Value) : List Value :=
  [.string matched] ++ captures.map (fun x => (x.map Value.string).getD .undefined) ++
    [.number (Number.ofInt pos),.string s] ++ (if groups = .undefined then [] else [groups])

def substitute (r : Realm) (replacement : Replacement) (matched s : JSString) (pos : Nat)
    (captures : List (Option JSString)) (groups : Value) : Program JSString := do
  match replacement with
  | .callback fn =>
    let v ← call fn .undefined (callbackArgs matched s pos captures groups)
    string r v
  | .template text =>
    let named ← if groups = .undefined then pure none else do pure (some (← toObject r groups))
    StringFn.getSubstitution r matched s pos captures named text

structure Output where
  accumulated : JSString := JSString.empty
  next : Nat := 0

/-- Even a match preceding the cursor performs all capture reads and the
replacement call. Only the concatenation is conditional on its position. -/
def replaceResult (r : Realm) (s : JSString) (replacement : Replacement)
    (out : Output) (result : ObjectId) : Program Output := do
  let count := (← lengthOfArrayLike r result) - 1
  let matched ← matchedString r result
  let index ← interpret (toIntegerOrInfinity r.options (← get result (key "index")))
  let position := index.clamp s.val.length
  let captures ← getCaptures r result count
  let groups ← get result (key "groups")
  let insert ← substitute r replacement matched s position captures groups
  if position < out.next then return out
  let preserved := StringFn.interval s out.next position
  let text ← buildString (out.accumulated.val ++ preserved.val ++ insert.val)
  return ⟨text,position + matched.val.length⟩

def finish (s : JSString) (out : Output) : Program Value := do
  if out.next ≥ s.val.length then return .string out.accumulated
  return .string (← buildString (out.accumulated.val ++ s.val.drop out.next))

def sticky (f : JSString) : Program JSString :=
  if f.val.contains 121 then pure f else buildString (f.val ++ [121])

def append (array : ObjectId) (length : Nat) (v : Value) : Program Unit := do
  createDataPropertyOrThrow array (← indexKey length) v

/-- The substring limit is checked before reading the next capture. Split
retains original captures, including undefined and non-string values. -/
def splitCaptures (r : Realm) (result array : ObjectId) (length limit : Nat) : Program Nat := do
  let count := (← lengthOfArrayLike r result) - 1
  let mut n := length
  for i in [:count] do
    append array n (← get result (← indexKey (i+1)))
    n := n + 1
    if n = limit then return n
  return n

structure SplitState where
  lastEnd : Nat := 0
  search : Nat := 0
  count : Nat := 0

def splitStep (r : Realm) (splitter array : ObjectId) (s : JSString) (unicode : Bool)
    (limit : Nat) (st : SplitState) : Program (SplitState ⊕ Unit) := do
  if st.search ≥ s.val.length then
    append array st.count (.string (StringFn.interval s st.lastEnd s.val.length))
    return .inr ()
  setLastIndex splitter st.search
  let some result ← regExpExec r splitter s |
    return .inl {st with search := RegExp.advanceStringIndex s st.search unicode}
  let stop := min (← readIndex r splitter).intForBits.toNat s.val.length
  if stop = st.lastEnd then
    return .inl {st with search := RegExp.advanceStringIndex s st.search unicode}
  append array st.count (.string (StringFn.interval s st.lastEnd st.search))
  if st.count + 1 = limit then return .inr ()
  let length ← splitCaptures r result array (st.count + 1) limit
  if length = limit then return .inr ()
  return .inl ⟨stop,stop,length⟩

end RegExpSymbolFn
open RegExpSymbolFn

def regExpMatch (r : Realm) (recv arg : Value) : Program Value := do
  let obj ← requireObject recv
  let s ← string r arg
  let f ← flags r obj
  unless f.val.contains 103 do return protoValue (← regExpExec r obj s)
  set obj (key "lastIndex") (.number .zero) true
  let array ← arrayCreate r 0
  Program.repeatFrom 0 fun count => do
    let some result ← regExpExec r obj s |
      return .inr (if count = 0 then .null else .object array)
    let matched ← matchedString r result
    append array count (.string matched)
    advanceEmpty r obj s (fullUnicode f) matched
    return .inl (count + 1)

def createRegExpStringIterator (r : Realm) (matcher : ObjectId) (s : JSString)
    (global fullUnicode : Bool) : Program ObjectId :=
  alloc {base := Ordinary.create (some r.regExpStringIteratorProto),
         regExpIterator := some {matcher, string := s, global, fullUnicode}}

def regExpMatchAll (r : Realm) (recv arg : Value) : Program Value := do
  let obj ← requireObject recv
  let s ← string r arg
  let ctor ← speciesConstructor r obj r.regExpConstructor
  let f ← flags r obj
  let matcher ← construct ctor [recv,.string f]
  let index ← readIndex r obj
  set matcher (key "lastIndex") (.number index) true
  return .object (← createRegExpStringIterator r matcher s (f.val.contains 103) (fullUnicode f))

def regExpSearch (r : Realm) (recv arg : Value) : Program Value := do
  let obj ← requireObject recv
  let s ← string r arg
  let previous ← get obj (key "lastIndex")
  if previous ≠ .number .zero then set obj (key "lastIndex") (.number .zero) true
  let result ← regExpExec r obj s
  let current ← get obj (key "lastIndex")
  unless current.sameValue previous do set obj (key "lastIndex") previous true
  let some matched := result | return .number Number.one.unaryMinus
  get matched (key "index")

def regExpReplace (r : Realm) (recv arg replacement : Value) : Program Value := do
  let obj ← requireObject recv
  let s ← string r arg
  let repl ← prepareReplacement r replacement
  let f ← flags r obj
  let results ← collect r obj s (f.val.contains 103) (fullUnicode f)
  let out ← results.foldlM (replaceResult r s repl) {}
  finish s out

def regExpSplit (r : Realm) (recv arg limit : Value) : Program Value := do
  let obj ← requireObject recv
  let s ← string r arg
  let ctor ← speciesConstructor r obj r.regExpConstructor
  let f ← flags r obj
  let splitter ← construct ctor [recv,.string (← sticky f)]
  let array ← arrayCreate r 0
  let n ← if limit = .undefined then pure (2^32 - 1 : Nat)
    else do pure (← interpret (toUint32 r.options limit)).toUint32
  if n = 0 then return .object array
  if s.val.isEmpty then
    if (← regExpExec r splitter s).isNone then createDataPropertyOrThrow array (key "0") (.string s)
    return .object array
  Program.repeatFrom {} (splitStep r splitter array s (fullUnicode f) n)
  return .object array

def regExpIteratorNext (r : Realm) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let some it := (← read obj).regExpIterator | .raise .typeError
  if it.done then return .object (← createIterResultObject r .undefined true)
  let result ← regExpExec r it.matcher it.string
  if result.isNone || !it.global then
    write obj {← read obj with regExpIterator := some {it with done := true}}
  else if let some matched := result then
    advanceEmpty r it.matcher it.string it.fullUnicode (← matchedString r matched)
  let v := (result.map Value.object).getD .undefined
  return .object (← createIterResultObject r v result.isNone)

end Ecma262.Runtime

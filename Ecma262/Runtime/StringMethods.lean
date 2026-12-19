module

public import Ecma262.Runtime.StringMethodIds
public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime

def StringStatic.name : StringStatic → JSString
  | .fromCharCode => lit "fromCharCode"
  | .fromCodePoint => lit "fromCodePoint"
  | .raw => lit "raw"

def StringMethod.name : StringMethod → JSString
  | .«at» => lit "at"
  | .charAt => lit "charAt"
  | .charCodeAt => lit "charCodeAt"
  | .codePointAt => lit "codePointAt"
  | .concat => lit "concat"
  | .endsWith => lit "endsWith"
  | .includes => lit "includes"
  | .indexOf => lit "indexOf"
  | .isWellFormed => lit "isWellFormed"
  | .lastIndexOf => lit "lastIndexOf"
  | .padEnd => lit "padEnd"
  | .padStart => lit "padStart"
  | .«repeat» => lit "repeat"
  | .replace => lit "replace"
  | .replaceAll => lit "replaceAll"
  | .slice => lit "slice"
  | .split => lit "split"
  | .startsWith => lit "startsWith"
  | .substring => lit "substring"
  | .toString => lit "toString"
  | .toWellFormed => lit "toWellFormed"
  | .trim => lit "trim"
  | .trimEnd => lit "trimEnd"
  | .trimStart => lit "trimStart"
  | .valueOf => lit "valueOf"

def symbolDescriptiveString (symbol : SymbolId) : Program JSString := do
  let desc ← Program.issue (.description symbol)
  buildString (literalUnits "Symbol(" ++ (desc.getD JSString.empty).val ++ [41])

def stringConstructor (r : Realm) (newTarget : Option ObjectId) (args : List Value) :
    Program Value := do
  let s ← match args,newTarget with
    | [],_ => pure JSString.empty
    | .symbol id :: _,none => symbolDescriptiveString id
    | v :: _,_ => interpret (toJSString r.options v)
  let some ctor := newTarget | return .string s
  let proto ← getPrototypeFromConstructor r ctor Realm.stringProto
  return .object (← stringCreate s (some proto))

def thisStringValue (recv : Value) : Program JSString := do
  match recv with
  | .string s => return s
  | .object o =>
    let .string s := (← read o).flavor | .raise .typeError
    return s
  | _ => .raise .typeError

namespace StringFn

def coerce (r : Realm) (recv : Value) : Program JSString := do
  Program.fromResult recv.requireObjectCoercible
  interpret (toJSString r.options recv)

/-- Use the integer inside ToUint16 directly, before its injection into
the Number domain. The unsigned remainder always fits a code unit. -/
def uint16CodeUnit (n : Extended) : Unit16 :=
  ⟨(toFixedSizeInteger n false 16 (by decide)).toNat, by
    cases n with
    | inf _ => exact Nat.zero_lt_succ _
    | finite z =>
      change (z % 65536).toNat < 65536
      omega⟩

theorem uint16_as_number (cfg : RealmOptions) (v : Value) :
    toUint16 cfg v = (do
      let n ← toIntegerOrInfinity cfg v
      return Number.ofInt (uint16CodeUnit n).val) := by
  unfold toUint16 fixedNumber
  apply congrArg (Bind.bind (toIntegerOrInfinity cfg v))
  funext n
  have h : 0 ≤ toFixedSizeInteger n false 16 (by decide) := by
    cases n with
    | inf _ => exact Int.le_refl _
    | finite z =>
      change 0 ≤ z % 65536
      omega
  simp [uint16CodeUnit,Int.toNat_of_nonneg h]

/-- §6.1.4 bounds every intermediate string-concatenation. Keep the
prefix reversed and cache its size so normal calls stay linear. At the
first oversized prefix, require that very String before any later
argument can be coerced. As elsewhere, no such String is representable. -/
def fromCharCode (r : Realm) (args : List Value) : Program JSString :=
  loop [] 0 args
where
  loop (rev : Units) (size : Nat) : List Value → Program JSString
    | [] => buildString rev.reverse
    | next :: rest => do
      let n ← interpret (toIntegerOrInfinity r.options next)
      let result := uint16CodeUnit n :: rev
      if size + 1 < 2^53 then loop result (size + 1) rest
      else buildString result.reverse

/-- Count code units, since an astral code point contributes two. -/
def fromCodePoint (r : Realm) (args : List Value) : Program JSString :=
  loop [] 0 args
where
  loop (rev : Units) (size : Nat) : List Value → Program JSString
    | [] => buildString rev.reverse
    | next :: rest => do
      let n ← interpret (toNumber r.options next)
      unless n.isIntegral do return ← .raise .rangeError
      if n.intForBits < 0 then return ← .raise .rangeError
      if h : n.intForBits.toNat < 1114112 then
        let fragment := UTF16.encode ⟨n.intForBits.toNat,h⟩
        let result := fragment.reverse ++ rev
        let size' := size + fragment.length
        if size' < 2^53 then loop result size' rest
        else buildString result.reverse
      else return ← .raise .rangeError

def raw (r : Realm) (template : Value) (substitutions : List Value) : Program JSString := do
  let cooked ← toObject r template
  let literals ← toObject r (← get cooked (key "raw"))
  let count ← lengthOfArrayLike r literals
  if count = 0 then return JSString.empty
  let mut result := JSString.empty
  for i in [:count] do
    let next ← get literals (← indexKey i)
    let s ← interpret (toJSString r.options next)
    result ← buildString (result.val ++ s.val)
    if i + 1 < count then
      if let some sub := substitutions[i]? then
        let subst ← interpret (toJSString r.options sub)
        result ← buildString (result.val ++ subst.val)
  return result

def singleton (u : Unit16) : JSString := ⟨[u], by show 1 < 2^53; decide⟩

def interval (s : JSString) (a b : Nat) : JSString :=
  ⟨(s.val.drop a).take (b-a), by
    have := s.property
    rw [List.length_take,List.length_drop]
    omega⟩

def position (s : JSString) (index : Extended) : Option (Fin s.val.length) :=
  match index with
  | .inf _ => none
  | .finite i =>
    if i < 0 then none
    else if h : i.toNat < s.val.length then some ⟨i.toNat,h⟩ else none

def atIndex (r : Realm) (recv index : Value) : Program Value := do
  let s ← coerce r recv
  let k ← interpret (toAbsoluteIndex r.options index s.val.length)
  let some i := position s k | return .undefined
  return .string (singleton s.val[i.val])

def charAt (r : Realm) (recv index : Value) : Program Value := do
  let s ← coerce r recv
  let some i := position s (← interpret (toIntegerOrInfinity r.options index)) |
    return .string JSString.empty
  return .string (singleton s.val[i.val])

def charCodeAt (r : Realm) (recv index : Value) : Program Value := do
  let s ← coerce r recv
  let some i := position s (← interpret (toIntegerOrInfinity r.options index)) |
    return .number .nan
  return .number (Number.ofInt s.val[i.val].val)

def codePointAt (r : Realm) (recv index : Value) : Program Value := do
  let s ← coerce r recv
  let some i := position s (← interpret (toIntegerOrInfinity r.options index)) |
    return .undefined
  return .number (Number.ofInt (UTF16.codePointAt s i).point.val)

def concat (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let mut result ← coerce r recv
  for next in args do
    let s ← interpret (toJSString r.options next)
    result ← buildString (result.val ++ s.val)
  return .string result

def searchText (r : Realm) (v : Value) : Program JSString := do
  if ← isRegExp r v then return ← .raise .typeError
  interpret (toJSString r.options v)

def clamp (r : Realm) (index : Value) (len : Nat) : Program Nat := do
  return (← interpret (toIntegerOrInfinity r.options index)).clamp len

def startsWith (r : Realm) (recv query start : Value) : Program Value := do
  let s ← coerce r recv
  let needle ← searchText r query
  let i ← clamp r start s.val.length
  return .boolean (JSString.matchAt s needle i)

def endsWith (r : Realm) (recv query stop : Value) : Program Value := do
  let s ← coerce r recv
  let needle ← searchText r query
  let j ← if stop = .undefined then pure s.val.length else clamp r stop s.val.length
  if j < needle.val.length then return .boolean false
  return .boolean (JSString.matchAt s needle (j - needle.val.length))

def includes (r : Realm) (recv query start : Value) : Program Value := do
  let s ← coerce r recv
  let needle ← searchText r query
  let i ← clamp r start s.val.length
  return .boolean (JSString.indexOf s needle i).isSome

def indexResult (result : Option Nat) : Value :=
  .number (Number.ofInt ((result.map Int.ofNat).getD (-1)))

def indexOf (r : Realm) (recv query start : Value) : Program Value := do
  let s ← coerce r recv
  let needle ← interpret (toJSString r.options query)
  let i ← clamp r start s.val.length
  return indexResult (JSString.indexOf s needle i)

theorem clamp_le (index : Extended) (n : Nat) : index.clamp n ≤ n := by
  cases index with
  | inf sign => cases sign <;> simp [Extended.clamp]
  | finite _ => exact Nat.min_le_left _ _

def lastIndexOf (r : Realm) (recv query start : Value) : Program Value := do
  let s ← coerce r recv
  let needle ← interpret (toJSString r.options query)
  let pos ← interpret (toNumber r.options start)
  if h : s.val.length < needle.val.length then return indexResult none else
    let maxStart := s.val.length - needle.val.length
    let k ← if pos = .nan then pure (Extended.inf false)
            else interpret (toIntegerOrInfinity r.options (.number pos))
    return indexResult (JSString.lastIndexOf s needle (k.clamp maxStart) (by
      have := clamp_le k maxStart
      unfold maxStart at *
      omega))

def slice (r : Realm) (recv start stop : Value) : Program Value := do
  let s ← coerce r recv
  let i ← interpret (toClampedIndex r.options start s.val.length)
  let j ← if stop = .undefined then pure s.val.length else
    interpret (toClampedIndex r.options stop s.val.length)
  return .string (interval s i j)

def substring (r : Realm) (recv start stop : Value) : Program Value := do
  let s ← coerce r recv
  let i ← clamp r start s.val.length
  let j ← if stop = .undefined then pure s.val.length else clamp r stop s.val.length
  return .string (interval s (min i j) (max i j))

def isWellFormed (r : Realm) (recv : Value) : Program Value := do
  return .boolean (UTF16.wellFormed (← coerce r recv))

def toWellFormed (r : Realm) (recv : Value) : Program Value := do
  return .string (UTF16.toWellFormed (← coerce r recv))

inductive Trim where
  | start | «end» | both
  deriving DecidableEq

def trimString (r : Realm) (v : Value) (placement : Trim) : Program Value := do
  let s ← coerce r v
  let white := fun u : Unit16 => NumericText.white u.val
  let head := if placement == .«end» then s.val else s.val.dropWhile white
  let us := if placement == .start then head else (head.reverse.dropWhile white).reverse
  return .string (← buildString us)

def repeatString (r : Realm) (recv count : Value) : Program Value := do
  let s ← coerce r recv
  let .finite n ← interpret (toIntegerOrInfinity r.options count) | .raise .rangeError
  if n < 0 then return ← .raise .rangeError
  if n = 0 ∨ s.val = [] then return .string JSString.empty
  return .string (← buildString (List.replicate n.toNat s.val).flatten)

inductive Placement where
  | start | «end»

def filler (fill : Units) (n : Nat) : Units :=
  (List.replicate (n / fill.length) fill).flatten ++ fill.take (n % fill.length)

def stringPad (s : JSString) (width : Nat) (fill : JSString) (side : Placement) :
    Program JSString := do
  if width ≤ s.val.length ∨ fill.val = [] then return s
  let extra := filler fill.val (width - s.val.length)
  match side with
  | .start => buildString (extra ++ s.val)
  | .«end» => buildString (s.val ++ extra)

def pad (r : Realm) (recv target fill : Value) (side : Placement) : Program Value := do
  let s ← coerce r recv
  let n := (← interpret (toLength r.options target)).intForBits.toNat
  if n ≤ s.val.length then return .string s
  let f ← if fill = .undefined then pure (lit " ") else interpret (toJSString r.options fill)
  return .string (← stringPad s n f side)

def toZeroPaddedDecimalString (n width : Nat) : Program JSString := do
  stringPad (← buildString (digits decimal n)) width (lit "0") .start

theorem index_bounds {s needle : JSString} {start i : Nat}
    (hit : JSString.indexOf s needle start = some i) :
    start ≤ i ∧ i + needle.val.length ≤ s.val.length := by
  have bounds := List.mem_range'_1.mp (List.mem_of_find?_eq_some hit)
  omega

/-- The next candidate is after the preceding match, even for a zero-width
match. The resulting list is determined before any callback runs. -/
def matchPositions (s needle : JSString) (start : Nat) : List Nat :=
  match _h : JSString.indexOf s needle start with
  | none => []
  | some i => i :: matchPositions s needle (i + max 1 needle.val.length)
termination_by s.val.length + 1 - start
decreasing_by
  have := index_bounds _h
  omega

/-- Each returned count is the number of units consumed after the first '$'.
If the initial two-digit reference is out of range, only its first digit is
consumed and the other digit remains in the template. -/
def numericRef (first : Unit16) (rest : Units) (captures : List (Option JSString)) :
    Units × Nat := Id.run do
  let mut i := first.val - 48
  let mut ref := [36,first]
  if let next :: _ := rest then
    if 48 ≤ next.val ∧ next.val ≤ 57 then
      let both := 10 * i + (next.val - 48)
      if both ≤ captures.length then
        i := both
        ref := [36,first,next]
  let count := ref.length - 1
  if i = 0 then return (ref,count)
  match captures[i-1]? with
  | some capture => return ((capture.getD JSString.empty).val,count)
  | none => return (ref,count)

def substitutionStep (r : Realm) (matched s : JSString) (pos : Nat)
    (captures : List (Option JSString)) (named : Option ObjectId)
    (first : Unit16) (rest : Units) : Program (Units × Nat) := do
  if first ≠ 36 then return ([first],0)
  let next :: tail := rest | return ([36],0)
  match next.val with
  | 36 => return ([36],1)
  | 96 => return (s.val.take pos,1)
  | 38 => return (matched.val,1)
  | 39 => return (s.val.drop (min (pos + matched.val.length) s.val.length),1)
  | 60 =>
    let some obj := named | return ([36,60],1)
    let close := tail.idxOf 62
    if close ≥ tail.length then return ([36,60],1)
    let groupName ← buildString (tail.take close)
    let value ← get obj (.str groupName)
    if value = .undefined then return ([],close+2)
    return ((← interpret (toJSString r.options value)).val,close+2)
  | n =>
    if 48 ≤ n ∧ n ≤ 57 then return numericRef next tail captures
    return ([36],0)

def getSubstitution (r : Realm) (matched s : JSString) (pos : Nat)
    (captures : List (Option JSString)) (named : Option ObjectId)
    (template : JSString) : Program JSString :=
  Program.repeatFrom (JSString.empty,template.val) fun (result,remaining) => do
    let first :: rest := remaining | return .inr result
    let (us,count) ← substitutionStep r matched s pos captures named first rest
    return .inl (← buildString (result.val ++ us),rest.drop count)

def requireGlobal (r : Realm) (o : ObjectId) : Program Unit := do
  if ← isRegExp r (.object o) then
    let flags ← get o (key "flags")
    let s ← coerce r flags
    unless s.val.contains 103 do .raise .typeError

def replace (r : Realm) (recv search replacement : Value) (all : Bool) : Program Value := do
  Program.fromResult recv.requireObjectCoercible
  if let .object obj := search then
    if all then requireGlobal r obj
    if let some f ← getMethod r search (.sym r.replaceSymbol) then
      return ← call (.object f) search [recv,replacement]
  let s ← interpret (toJSString r.options recv)
  let needle ← interpret (toJSString r.options search)
  let template ← if ← isCallable replacement then pure none
    else do pure (some (← interpret (toJSString r.options replacement)))
  let hits := if all then matchPositions s needle 0 else (JSString.indexOf s needle 0).toList
  if hits.isEmpty then return .string s
  let mut result := JSString.empty
  let mut cursor := 0
  for hit in hits do
    let preserved := interval s cursor hit
    let insert ← match template with
      | some text => getSubstitution r needle s hit [] none text
      | none => do
        let value ← call replacement .undefined [.string needle,.number (Number.ofInt hit),.string s]
        interpret (toJSString r.options value)
    result ← buildString (result.val ++ preserved.val ++ insert.val)
    cursor := hit + needle.val.length
  if cursor < s.val.length then result ← buildString (result.val ++ s.val.drop cursor)
  return .string result

def splitText (s sep : JSString) (limit : Nat) : List JSString := Id.run do
  if limit = 0 then return []
  if sep.val.isEmpty then return (s.val.take limit).map singleton
  if s.val.isEmpty then return [s]
  let mut cursor := 0
  let mut result := []
  for hit in matchPositions s sep 0 do
    result := interval s cursor hit :: result
    if result.length = limit then return result.reverse
    cursor := hit + sep.val.length
  return (interval s cursor s.val.length :: result).reverse

def split (r : Realm) (recv separator limit : Value) : Program Value := do
  Program.fromResult recv.requireObjectCoercible
  if let .object _ := separator then
    if let some f ← getMethod r separator (.sym r.splitSymbol) then
      return ← call (.object f) separator [recv,limit]
  let s ← interpret (toJSString r.options recv)
  let n ← if limit = .undefined then pure (2^32 - 1 : Nat)
    else do pure (← interpret (toUint32 r.options limit)).toUint32
  let sep ← interpret (toJSString r.options separator)
  let items := if n = 0 then [] else if separator = .undefined then [s] else splitText s sep n
  return .object (← createArrayFromList r (items.map Value.string))

end StringFn

def stringStatic (r : Realm) (op : StringStatic) (args : List Value) : Program Value := do
  let s ← match op with
    | .fromCharCode => StringFn.fromCharCode r args
    | .fromCodePoint => StringFn.fromCodePoint r args
    | .raw => StringFn.raw r (argument args 0) args.tail
  return .string s

def stringMethod (r : Realm) (op : StringMethod) (recv : Value) (args : List Value) :
    Program Value :=
  let a := argument args 0
  let b := argument args 1
  match op with
  | .«at» => StringFn.atIndex r recv a
  | .charAt => StringFn.charAt r recv a
  | .charCodeAt => StringFn.charCodeAt r recv a
  | .codePointAt => StringFn.codePointAt r recv a
  | .concat => StringFn.concat r recv args
  | .endsWith => StringFn.endsWith r recv a b
  | .includes => StringFn.includes r recv a b
  | .indexOf => StringFn.indexOf r recv a b
  | .isWellFormed => StringFn.isWellFormed r recv
  | .lastIndexOf => StringFn.lastIndexOf r recv a b
  | .padEnd => StringFn.pad r recv a b .«end»
  | .padStart => StringFn.pad r recv a b .start
  | .«repeat» => StringFn.repeatString r recv a
  | .replace => StringFn.replace r recv a b false
  | .replaceAll => StringFn.replace r recv a b true
  | .slice => StringFn.slice r recv a b
  | .split => StringFn.split r recv a b
  | .startsWith => StringFn.startsWith r recv a b
  | .substring => StringFn.substring r recv a b
  | .toString | .valueOf => do return .string (← thisStringValue recv)
  | .toWellFormed => StringFn.toWellFormed r recv
  | .trim => StringFn.trimString r recv .both
  | .trimEnd => StringFn.trimString r recv .«end»
  | .trimStart => StringFn.trimString r recv .start

end Ecma262.Runtime

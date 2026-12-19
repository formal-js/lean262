module

public import Ecma262.Runtime.ObjectBuiltins

@[expose] public section

namespace Ecma262.Runtime.JSON

def hexUnit (n : Nat) : Unit16 :=
  if h : n % 16 < 10 then ⟨48 + n % 16, by omega⟩ else ⟨87 + n % 16, by omega⟩

def unicodeEscape (u : Unit16) : Units :=
  [92,117,hexUnit (u.val / 4096),hexUnit (u.val / 256),hexUnit (u.val / 16),hexUnit u.val]

def quotePoint (p : CodePoint) : Units :=
  match p.val with
  | 8 => [92,98]
  | 9 => [92,116]
  | 10 => [92,110]
  | 12 => [92,102]
  | 13 => [92,114]
  | 34 => [92,34]
  | 92 => [92,92]
  | _ =>
    if h : p.val < 32 ∨ 55296 ≤ p.val ∧ p.val < 57344 then
      unicodeEscape ⟨p.val,by omega⟩
    else UTF16.encode p

def quotedUnits (s : JSString) : Units :=
  34 :: (UTF16.stringToCodePoints s).flatMap quotePoint ++ [34]

def quoteJSONString (s : JSString) : Program JSString := buildString (quotedUnits s)

/- After the mandatory first/last code-unit checks in JSON.rawJSON, only
the four primitive forms of ECMA-404 sections 4–5, 8 and 9 can match.
ParseJSON's value and tree are discarded here. The original spelling is
retained, including number exponents, negative zero and escape sequences.
All syntax characters are ASCII. Surrogate pairs and single surrogates
fall entirely in the allowed unescaped character range. -/
def digit (n : Nat) : Bool := 48 ≤ n && n ≤ 57
def isHex (n : Nat) : Bool :=
  digit n || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)

def stringTail : Units → Bool
  | [] => false
  | u :: rest =>
    if u.val == 34 then rest.isEmpty
    else if u.val == 92 then
      match rest with
      | [] => false
      | v :: tail =>
        if v.val == 117 then
          match tail with
          | a :: b :: c :: d :: more =>
            isHex a.val && isHex b.val && isHex c.val && isHex d.val && stringTail more
          | _ => false
        else [34,92,47,98,102,110,114,116].contains v.val && stringTail tail
    else 32 ≤ u.val && stringTail rest

def exponentPart (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | e :: rest =>
    let digits := match rest with
      | 43 :: more | 45 :: more => more
      | _ => rest
    (e == 69 || e == 101) && !digits.isEmpty && digits.all digit

def fractionPart (xs : List Nat) : Bool :=
  match xs with
  | 46 :: d :: more => digit d && exponentPart (more.dropWhile digit)
  | _ => exponentPart xs

def numberToken (xs : List Nat) : Bool :=
  let unsigned := match xs with | 45 :: tail => tail | _ => xs
  match unsigned with
  | [] => false
  | 48 :: rest => fractionPart rest
  | d :: rest => digit d && fractionPart (rest.dropWhile digit)

def boundary (u : Unit16) : Bool :=
  (97 ≤ u.val && u.val ≤ 122) || digit u.val || u.val == 34

def rawToken (us : Units) : Bool :=
  match us with
  | [] => false
  | u :: rest =>
    ((boundary u || u.val == 45) && (u :: rest).getLast?.any boundary) &&
      (if u.val == 34 then stringTail rest
       else us == (lit "null").val || us == (lit "true").val ||
         us == (lit "false").val || numberToken (us.map Fin.val))

def isRawJSON (v : Value) : Program Value := do
  let .object obj := v | return .boolean false
  return .boolean (← read obj).isRawJSON

def rawJSON (r : Realm) (text : Value) : Program Value := do
  let json ← interpret (toJSString r.options text)
  unless rawToken json.val do return ← .raise .syntaxError
  let obj ← alloc {base := Ordinary.create none,isRawJSON := true}
  createDataPropertyOrThrow obj (key "rawJSON") (.string json)
  let _ ← setIntegrityLevel obj .frozen
  return .object obj

structure SerializationRecord where
  replacer : Option ObjectId := none
  propertyList : Option (List JSString) := none
  gap : JSString := JSString.empty
  stack : List ObjectId := []
  indent : JSString := JSString.empty

def propertyItem (r : Realm) (v : Value) : Program (Option JSString) := do
  match v with
  | .string s => return some s
  | .number _ => return some (← interpret (toJSString r.options v))
  | .object o =>
    let cell ← read o
    match cell.flavor,cell.primitive with
    | .string _,_ | _,some (.number _) => return some (← interpret (toJSString r.options v))
    | _,_ => return none
  | _ => return none

def replacerRecord (r : Realm) (replacer : Value) : Program SerializationRecord := do
  let .object o := replacer | return {}
  if ← isCallable replacer then return {replacer := some o}
  unless ← isArray replacer do return {}
  let len ← lengthOfArrayLike r o
  let mut keys : List JSString := []
  for i in [:len] do
    let value ← get o (← indexKey i)
    if let some s ← propertyItem r value then
      unless keys.contains s do keys := s :: keys
  return {propertyList := some keys.reverse}

def unboxSpace (r : Realm) (v : Value) : Program Value := do
  let .object o := v | return v
  let cell ← read o
  match cell.primitive,cell.flavor with
  | some (.number _),_ => return .number (← interpret (toNumber r.options v))
  | _,.string _ => return .string (← interpret (toJSString r.options v))
  | _,_ => return v

def gapString (r : Realm) (space : Value) : Program JSString := do
  match ← unboxSpace r space with
  | .number n =>
    let i ← interpret (toIntegerOrInfinity r.options (.number n))
    return ⟨List.replicate (i.clamp 10) 32,by
      simp only [List.length_replicate]
      cases i with
      | inf b => cases b <;> decide
      | finite z => change min 10 z.toNat < 2^53; omega⟩
  | .string s => return ⟨s.val.take 10, by rw [List.length_take]; omega⟩
  | _ => return JSString.empty

def transformed (r : Realm) (state : SerializationRecord) (k : JSString) (holder : ObjectId) :
    Program Value := do
  let mut v ← get holder (.str k)
  match v with
  | .object _ | .bigint _ =>
    let meth ← getV r v (key "toJSON")
    if ← isCallable meth then v ← call meth v [.string k]
  | _ => pure ()
  if let some f := state.replacer then
    v ← call (.object f) (.object holder) [.string k,v]
  return v

def unbox (r : Realm) (cell : Cell) (v : Value) : Program Value := do
  match cell.primitive,cell.flavor with
  | some (.number _),_ => return .number (← interpret (toNumber r.options v))
  | _,.string _ => return .string (← interpret (toJSString r.options v))
  | some (.boolean b),_ => return .boolean b
  | some (.bigint z),_ => return .bigint z
  | _,_ => return v

/- A continuation frame saves the remaining keys or index range. Access to
each value is delayed until all observable work on earlier entries ends. -/
inductive Remaining where
  | array (index length : Nat)
  | object (keys : List JSString)

structure Frame where
  state : SerializationRecord
  owner : ObjectId
  stepBack : JSString
  remaining : Remaining
  reversed : List JSString := []

def push (state : SerializationRecord) (o : ObjectId) : Program SerializationRecord := do
  if state.stack.contains o then return ← .raise .typeError
  let indent ← buildString (state.indent.val ++ state.gap.val)
  return {state with stack := o :: state.stack,indent}

def enterObject (r : Realm) (state : SerializationRecord) (o : ObjectId) : Program Frame := do
  let nested ← push state o
  let keys ← match state.propertyList with
    | some keys => pure keys
    | none => do
      let names ← enumerableOwnProperties r o .key
      names.mapM fun name => do
        let .string k := name | required none
        return k
  return {state := nested,owner := o,stepBack := state.indent,remaining := .object keys}

def enterArray (r : Realm) (state : SerializationRecord) (o : ObjectId) : Program Frame := do
  let nested ← push state o
  let len ← lengthOfArrayLike r o
  return {state := nested,owner := o,stepBack := state.indent,remaining := .array 0 len}

inductive Action where
  | visit (state : SerializationRecord) (k : JSString) (holder : ObjectId)
  | next (frame : Frame)
  | deliver (out : Option JSString)

def render (r : Realm) (state : SerializationRecord) (v : Value) : Program Action := do
  match v with
  | .null => return .deliver (some (lit "null"))
  | .boolean b => return .deliver (some (if b then lit "true" else lit "false"))
  | .string s => return .deliver (some (← quoteJSONString s))
  | .number n =>
    if n.isFinite then return .deliver (some (← interpret (toJSString r.options v)))
    return .deliver (some (lit "null"))
  | .bigint _ => .raise .typeError
  | .object o =>
    if ← isCallable v then return .deliver none
    if ← isArray v then return .next (← enterArray r state o)
    return .next (← enterObject r state o)
  | _ => return .deliver none

def visitProperty (r : Realm) (state : SerializationRecord) (k : JSString) (holder : ObjectId) :
    Program Action := do
  let v ← transformed r state k holder
  if let .object o := v then
    let cell ← read o
    if cell.isRawJSON then
      let .string text ← get o (key "rawJSON") | required none
      return .deliver (some text)
    return ← render r state (← unbox r cell v)
  render r state v

def appendMember (f : Frame) (k : JSString) (out : Option JSString) : Program Frame := do
  match f.remaining with
  | .array .. => return {f with reversed := out.getD (lit "null") :: f.reversed}
  | .object .. =>
    let some s := out | return f
    let name ← quoteJSONString k
    let colon : Units := if f.state.gap.val.isEmpty then [58] else [58,32]
    let entry ← buildString (name.val ++ colon ++ s.val)
    return {f with reversed := entry :: f.reversed}

def frameUnits (f : Frame) : Units :=
  let (l,r) : Unit16 × Unit16 := match f.remaining with
    | .array .. => (91,93)
    | .object .. => (123,125)
  if f.reversed.isEmpty then [l,r] else
    let compact := f.state.gap.val.isEmpty
    let before : Units := if compact then [] else 10 :: f.state.indent.val
    let after : Units := if compact then [] else 10 :: f.stepBack.val
    let pieces := f.reversed.reverse.map Subtype.val
    [l] ++ before ++ List.intercalate (44 :: before) pieces ++ after ++ [r]

structure Pending where
  parent : Frame
  name : JSString

abbrev Machine := Action × List Pending

def advance (r : Realm) (m : Machine) : Program (Machine ⊕ Option JSString) := do
  let (action,stack) := m
  match action with
  | .visit state k holder => return .inl (← visitProperty r state k holder,stack)
  | .deliver out =>
    match stack with
    | [] => return .inr out
    | p :: more => return .inl (.next (← appendMember p.parent p.name out),more)
  | .next frame =>
    match frame.remaining with
    | .object (k :: more) =>
      let parent := {frame with remaining := .object more}
      return .inl (.visit frame.state k frame.owner,⟨parent,k⟩ :: stack)
    | .array i len =>
      if i < len then
        let .str k ← indexKey i | required none
        let parent := {frame with remaining := .array (i+1) len}
        return .inl (.visit frame.state k frame.owner,⟨parent,k⟩ :: stack)
    | .object [] => pure ()
    return .inl (.deliver (some (← buildString (frameUnits frame))),stack)

def run (r : Realm) (a : Action) : Program (Option JSString) :=
  Program.repeatFrom (a,[]) (advance r)

def serializeJSONProperty (r : Realm) (state : SerializationRecord) (k : JSString)
    (holder : ObjectId) : Program (Option JSString) :=
  run r (.visit state k holder)

def serializeJSONObject (r : Realm) (state : SerializationRecord) (obj : ObjectId) :
    Program JSString := do
  required (← run r (.next (← enterObject r state obj)))

def serializeJSONArray (r : Realm) (state : SerializationRecord) (obj : ObjectId) :
    Program JSString := do
  required (← run r (.next (← enterArray r state obj)))

def stringify (r : Realm) (value replacer space : Value) : Program Value := do
  let record ← replacerRecord r replacer
  let gap ← gapString r space
  let wrapper ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow wrapper (.str JSString.empty) value
  let result ← serializeJSONProperty r {record with gap} JSString.empty wrapper
  return (result.map Value.string).getD .undefined

theorem hexUnit_digitValue (n : Nat) : NumericText.digitValue (hexUnit n).val = n % 16 := by
  unfold NumericText.digitValue hexUnit
  split <;> dsimp <;> repeat' first | omega | split

end Ecma262.Runtime.JSON

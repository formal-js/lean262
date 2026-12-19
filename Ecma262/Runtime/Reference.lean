module

public import Ecma262.Runtime.Bindings
public import Ecma262.Runtime.Iterator

@[expose] public section

namespace Ecma262.Runtime

inductive Operand where
  | value (v : Value)
  | ref (record : Reference)

def referenceKey (r : Realm) : Value → Program Key
  | .string s => return .str s
  | .symbol s => return .sym s
  | v => propertyKey r v

/-- A read may change [[ReferencedName]]. Keep the resulting Reference
Record for the write of an update expression or compound assignment. -/
def readOperand (r : Realm) (operand : Operand) : Program (Value × Operand) := do
  let .ref ref := operand | let .value v := operand | required none
                            return (v,operand)
  match ref.base with
  | .unresolved _ => .raise .referenceError
  | .binding env n => return (← getBindingValue env n ref.strict,operand)
  | .property base name receiver =>
    let obj ← toObject r base
    match name with
    | .inr n => return (← privateGet obj n,operand)
    | .inl raw =>
      let k ← referenceKey r raw
      let normalized := Operand.ref ⟨.property base (.inl (keyValue k)) receiver,ref.strict⟩
      return (← invoke obj (.get k (receiver.getD base)),normalized)

def getValue (r : Realm) (operand : Operand) : Program Value := do
  return (← readOperand r operand).1

def putValue (r : Realm) (operand : Operand) (value : Value) : Program Unit := do
  let .ref ref := operand | .raise .referenceError
  match ref.base with
  | .unresolved name =>
    if ref.strict then return ← .raise .referenceError
    set r.globalObject (.str name) value false
  | .binding env n => setMutableBinding env n value ref.strict
  | .property base name receiver =>
    let obj ← toObject r base
    match name with
    | .inr n => privateSet obj n value
    | .inl raw =>
      let k ← referenceKey r raw
      let ok ← invoke obj (.set k value (receiver.getD base))
      if !ok && ref.strict then .raise .typeError

def initializeReferencedBinding (ref : Reference) (v : Value) : Program Unit := do
  let .binding env name := ref.base | required none
  initializeBinding env name v

def deleteOperand (r : Realm) (operand : Operand) : Program Bool := do
  let .ref ref := operand | return true
  match ref.base with
  | .unresolved _ => if ref.strict then required none else return true
  | .binding id n => deleteBinding id n
  | .property _ (.inr _) _ => required none
  | .property _ (.inl _) (some _) => .raise .referenceError
  | .property base (.inl raw) none =>
    let obj ← toObject r base
    let ok ← invoke obj (.delete (← referenceKey r raw))
    if !ok && ref.strict then return ← .raise .typeError
    return ok

def typeofOperand (r : Realm) (operand : Operand) : Program JSString := do
  if let .ref ⟨.unresolved _,_⟩ := operand then return lit "undefined"
  match ← getValue r operand with
  | .undefined => return lit "undefined"
  | .null => return lit "object"
  | .string _ => return lit "string"
  | .symbol _ => return lit "symbol"
  | .boolean _ => return lit "boolean"
  | .number _ => return lit "number"
  | .bigint _ => return lit "bigint"
  | .object obj =>
    if r.options.web.enabled && r.options.web.hasIsHTMLDDA obj then return lit "undefined"
    if (← read obj).callable then return lit "function"
    return lit "object"

abbrev Evaluation := Program Operand
abbrev Arguments := Program (List Value)
def evalValue (r : Realm) (expr : Evaluation) : Program Value := do getValue r (← expr)

def evaluatePropertyAccessWithExpressionKey (r : Realm) (base : Value) (expr : Evaluation)
    (strict : Bool) : Program Reference := do
  let raw ← evalValue r expr
  return ⟨.property base (.inl raw) none,strict⟩

def evaluatePropertyAccessWithIdentifierKey (base : Value) (name : JSString) (strict : Bool) :
    Reference := ⟨.property base (.inl (.string name)) none, strict⟩

def evaluateNew (r : Realm) (expr : Evaluation) (args : Arguments) : Program Value := do
  let ctor ← evalValue r expr
  let actual ← args
  unless ← isConstructor ctor do return ← .raise .typeError
  return .object (← construct (← requireObject ctor) actual)

def callReceiver : Operand → Program Value
  | .value _ => return .undefined
  | .ref ⟨.property base _ receiver,_⟩ => return receiver.getD base
  | .ref ⟨.binding env _,_⟩ => do return (← readEnv env).withBaseObject
  | .ref ⟨.unresolved _,_⟩ => required none

def evaluateCall (fn : Value) (source : Operand) (args : Arguments) (tailPosition : Bool) :
    Program Value := do
  let recv ← callReceiver source
  let actual ← args
  unless ← isCallable fn do return ← .raise .typeError
  if tailPosition then prepareForTailCall
  call fn recv actual

def getSuperConstructor : Program Value := do
  let .function f := (← getThisEnvironment).2 | required none
  return protoValue (← invoke f.functionObject .getProto)

def makeSuperPropertyReference (actualThis raw : Value) (strict : Bool) : Program Reference := do
  let .function f := (← getThisEnvironment).2 | required none
  let base ← getSuperBase f
  return ⟨.property base (.inl raw) (some actualThis),strict⟩

def superProperty (r : Realm) (expr : Evaluation) (strict : Bool) : Program Reference := do
  let actualThis ← resolveThisBinding
  makeSuperPropertyReference actualThis (← evalValue r expr) strict

def superCall (r : Realm) (args : Arguments) : Program Value := do
  let .object nt ← getNewTarget | required none
  let ctor ← getSuperConstructor
  let actual ← args
  unless ← isConstructor ctor do return ← .raise .typeError
  let result ← construct (← requireObject ctor) actual (some nt)
  let (eid,.function f) ← getThisEnvironment | required none
  let _ ← bindThisValue eid (.object result)
  initializeInstanceElements r result f.functionObject
  return .object result

def update (r : Realm) (target : Evaluation) (webCompat increment postfixForm : Bool) :
    Program Value := do
  let operand ← target
  if webCompat then return ← .raise .referenceError
  let (v,ref) ← readOperand r operand
  let old ← interpret (toNumeric r.options v)
  let (before,after) : Value × Value := match old with
    | .number x => (.number x,.number (if increment then x.add (Number.ofInt 1)
                                       else x.subtract (Number.ofInt 1)))
    | .bigint z => (.bigint z,.bigint (if increment then BigInt.add z 1 else BigInt.subtract z 1))
  putValue r ref after
  return if postfixForm then before else after

inductive Unary where | delete | void | typeOf | plus | minus | complement | negation

def unary (r : Realm) (op : Unary) (expr : Evaluation) : Program Value := do
  let x ← expr
  match op with
  | .delete => return .boolean (← deleteOperand r x)
  | .typeOf => return .string (← typeofOperand r x)
  | .void => let _ ← getValue r x; return .undefined
  | .negation => return .boolean (!(← getValue r x).toBoolean r.options.web)
  | .plus => return .number (← interpret (toNumber r.options (← getValue r x)))
  | .minus =>
    match ← interpret (toNumeric r.options (← getValue r x)) with
    | .number n => return .number n.unaryMinus
    | .bigint z => return .bigint (BigInt.unaryMinus z)
  | .complement =>
    match ← interpret (toNumeric r.options (← getValue r x)) with
    | .number n => return .number n.bitwiseNOT
    | .bigint z => return .bigint (BigInt.bitwiseNOT z)

theorem normalized_key_no_effect (r : Realm) (k : Key) :
    referenceKey r (keyValue k) = Program.done k := by cases k <;> rfl

theorem unresolved_typeof (r : Realm) (n : JSString) (s : Bool) :
    typeofOperand r (.ref ⟨.unresolved n,s⟩) = Program.done (lit "undefined") := rfl

end Ecma262.Runtime

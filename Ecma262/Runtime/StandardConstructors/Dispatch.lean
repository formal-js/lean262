module

public import Ecma262.Runtime.StandardConstructors.Family
public import Ecma262.Runtime.ReferenceRecords.Super
public import Ecma262.Runtime.Instances
public import Ecma262.Runtime.StringInstances
public import Ecma262.Runtime.ArrayInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

def numberInput (r : Realm) : List Value → Program Number
  | [] => pure Number.zero
  | v :: _ => do
    match ← interpret (toNumeric r.options v) with
    | .bigint n => pure (Number.ofInt n)
    | .number n => pure n

def stringInput (r : Realm) (callMode : Bool) : List Value → Program JSString
  | [] => pure JSString.empty
  | .symbol id :: _ => if callMode then symbolDescriptiveString id
                      else interpret (toJSString r.options (.symbol id))
  | v :: _ => interpret (toJSString r.options v)

def asValue (p : Program ObjectId) : Program Value := do return .object (← p)

def convert (r : Realm) (args : List Value) : Kind → Program Value
  | .number => do return .number (← numberInput r args)
  | .bigint => do
    let p ← interpret (toPrimitive r.options (argument args 0) .number)
    if let .number n := p.val then return .bigint (← interpret (numberToBigInt n))
    return .bigint (← interpret (toBigInt r.options p.val))
  | .date => do return .string (← LocalDateFn.toDateString r (← dateNow))
  | .string => do return .string (← stringInput r true args)
  | .array => asValue (arrayConstructor r r.arrayConstructor (some r.arrayConstructor) args)

def create (r : Realm) (target : ObjectId) (args : List Value) : Kind → Program ObjectId
  | .number => do boxed r target Realm.numberProto (.number (← numberInput r args))
  | .bigint => .raise .typeError
  | .date => dateConstructor r target args
  | .string => do
    let s ← stringInput r false args
    let proto ← getPrototypeFromConstructor r target Realm.stringProto
    stringCreate s (some proto)
  | .array => arrayConstructor r r.arrayConstructor (some target) args

theorem call_algorithm (k : Kind) (r : Realm) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) :
    builtinCall r (k.ctor r) k.code recv args opts = convert r args k := by
  cases k <;> first | rfl | skip
  case number =>
    change numberConstructor r none args = _
    cases args with
    | nil => rfl
    | cons a as =>
      simp only [numberConstructor,convert,numberInput,Bind.bind,Program.bind_assoc]
      congr 1; funext num; cases num <;> rfl
  case string => cases args with
    | nil => rfl
    | cons a as => cases a <;> rfl

private theorem right_unit (p : Program α) : Program.bind p (fun x => .done x) = p := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [Program.bind, *]

theorem construct_algorithm (k : Kind) (r : Realm) (args : List Value)
    (target : ObjectId) (opts : ScriptSyntax.Options) :
    builtinConstruct r (k.ctor r) k.code args target opts = some (create r target args k) := by
  cases k <;> first | rfl | skip
  case number =>
    change some (Program.bind (numberConstructor r (some target) args) requireObject) = _
    rw [show numberConstructor r (some target) args =
        Program.bind (numberInput r args) (fun n => asValue (boxed r target Realm.numberProto (.number n))) by
      cases args <;> first | rfl | simp only [numberConstructor,numberInput,Bind.bind,Program.bind_assoc]; congr 1; funext num; cases num <;> rfl]
    rw [Program.bind_assoc]
    congr 2
    funext n
    rw [asValue,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    exact right_unit _
  case string =>
    change some (Program.bind (stringConstructor r (some target) args) requireObject) = _
    rw [show stringConstructor r (some target) args =
        Program.bind (stringInput r false args) (fun s => Program.bind
          (getPrototypeFromConstructor r target Realm.stringProto) (fun p => asValue (stringCreate s (some p)))) by
      cases args with
      | nil => rfl
      | cons a as => cases a <;> rfl]
    rw [Program.bind_assoc]
    congr 2
    funext s
    rw [Program.bind_assoc]
    congr 1
    funext p
    rw [asValue,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    exact right_unit _

def context (r : Realm) (k : Kind) : ExecutionContext :=
  {realm := r,function := some (k.ctor r)}

def active (r : Realm) (k : Kind) (p : Program α) := withContext (context r k) (exposeThrow r p)

theorem Installed.construct_iff (live : Installed r h k) (args : List Value)
    (target : ObjectId) {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host policy) h (construct (k.ctor r) args (some target)) final out ↔
      Runs (ecmaDispatch caller opts host policy) h (active r k (create r target args k)) final out := by
  obtain ⟨c,found,tag,owner,_,ctor,_⟩ := live.function
  apply StringInstances.invoke_iff found
  simp [ecmaDispatch,runtimeDispatch,builtinBody,tag,owner,ctor,construct_algorithm,active,context]

theorem Installed.call_iff (live : Installed r h k) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object (k.ctor r)) recv args) final out ↔
      Runs (ecmaDispatch caller opts host policy) h (active r k (convert r args k)) final out := by
  obtain ⟨c,found,tag,owner,callable,_⟩ := live.function
  have disp : (ecmaDispatch caller opts host policy).body h.contexts (k.ctor r) c (.call recv args) =
      some (active r k (convert r args k)) := by
    simp [ecmaDispatch,runtimeDispatch,builtinBody,tag,owner,call_algorithm,active,context]
  rw [← StringInstances.invoke_iff found disp]
  constructor
  · intro run
    cases run with
    | step cmd next =>
      obtain ⟨_,actual,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases found.symm.trans actual
      simpa only [Program.bind,callable,ite_true] using next
  · intro run
    refine .step (.read found) ?_
    simpa only [Program.bind,callable,ite_true] using run

end Ecma262.Runtime.StandardConstructors

module

public import Ecma262.Runtime.Invariants.Ordinary
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.Invariants

/-- This classification uses the installed family of internal methods.
An exotic implementation does not change families because a particular
set of calls happens to agree with the ordinary algorithms. -/
inductive Family where
  | ordinary | ecmaFunction | builtin | bound | array | string | mappedArguments
  | typedArray | moduleNamespace | immutablePrototype | proxy | host
  deriving DecidableEq

def family (c : Cell) : Family :=
  match c.flavor with
  | .function _ => .ecmaFunction
  | .builtin _ | .revoker _ => .builtin
  | .bound .. => .bound
  | .array => .array
  | .string _ => .string
  | .mappedArguments _ => .mappedArguments
  | .moduleNamespace .. => .moduleNamespace
  | .immutablePrototype => .immutablePrototype
  | .proxy _ => .proxy
  | .hostExotic => .host
  | .unbackedTypedArray => .typedArray
  | .ordinary => if c.typedArray.isSome then .typedArray else .ordinary

def ordinary (c : Cell) : Bool :=
  match family c with
  | .ordinary | .ecmaFunction | .builtin => true
  | _ => false

def exotic (c : Cell) : Bool := !ordinary c

/-- The eleven operations common to all objects, plus the two optional
operations. The latter are available exactly as indicated by the object's
internal method flags. -/
def hasMethod (c : Cell) : Method α → Bool
  | .call .. => c.callable
  | .construct .. => c.constructor
  | m => essential m

/-- Which standard definition is specified for each operation. For
immutable-prototype exotics only SetPrototypeOf is fixed by that
classification. Other methods must be specified independently. -/
def implementation (f : Family) (m : Method α) : Family :=
  match f with
  | .ordinary => .ordinary
  | .ecmaFunction | .builtin | .bound =>
    match m with | .call .. | .construct .. => f | _ => .ordinary
  | .array => match m with | .defineOwn .. => f | _ => .ordinary
  | .string => match m with | .own _ | .defineOwn .. | .ownKeys => f | _ => .ordinary
  | .mappedArguments =>
    match m with
    | .own _ | .defineOwn .. | .get .. | .set .. | .delete _ => f
    | _ => .ordinary
  | .typedArray =>
    match m with
    | .prevent | .own _ | .defineOwn .. | .has _ | .get .. | .set .. | .delete _ | .ownKeys => f
    | _ => .ordinary
  | .immutablePrototype => match m with | .setProto _ => f | _ => .host
  | .moduleNamespace | .proxy | .host => f

/-- Every supported use must have an algorithm. The implementation's
explicitly unsupported exotic uses must run a TypeError path. Absence
of a method body supplies no such path in the runtime semantics. -/
def unsupportedExoticUse (δ : Dispatch) (h : Heap) (o : ObjectId) (m : Method α) : Prop :=
  ∃ c, h.objects o = some c ∧ exotic c = true ∧
    (∃ finish, Runs δ h (invoke o m) finish (.error (.fault .typeError))) ∧
    ∀ finish result, Runs δ h (invoke o m) finish result → result = .error (.fault .typeError)

/-- Ordinary algorithms use the actual dispatch recursively. This checks
even a specialized implementation (for example, string index deletion)
against the prescribed method's runs, not against the ordinary storage
of the exotic object. -/
def behavesAs (δ : Dispatch) (h : Heap) (body reference : Program α) : Prop :=
  ∀ h' result, Runs δ h body h' result ↔ Runs δ h reference h' result

/-- OrdinaryDelete consults the target's actual GetOwnProperty. Among
the standard objects using OrdinaryDelete, the String exotic overrides
that query. Its virtual indices are not entries in the ordinary store. -/
def ordinaryReference (o : ObjectId) (c : Cell) : Method α → Option (Program α)
  | .delete k =>
    match c.flavor with
    | .string _ => some (do
      let some p ← invoke o (.own k) | return true
      if !p.configurable then return false
      write o { c with base := c.base.remove k }
      return true)
    | _ => ordinaryBody o c (.delete k)
  | m => ordinaryBody o c m

/-- SetImmutablePrototype consults the actual GetPrototypeOf, even
on an immutable-prototype object with other host-defined methods. -/
def immutableReference (o : ObjectId) : Method α → Option (Program α)
  | .setProto p => some (do return decide (p = (← invoke o .getProto)))
  | _ => none

def prescribed (r : Realm) (opts : ScriptSyntax.Options) (δ : Dispatch) (h : Heap)
    (o : ObjectId) (c : Cell) (m : Method α) (body : Program α) : Prop :=
  let agrees := fun (reference : Option (Program α)) =>
    ∃ p, reference = some p ∧ behavesAs δ h body p
  match implementation (family c) m with
  | .ordinary => agrees (ordinaryReference o c m)
  | .immutablePrototype => agrees (immutableReference o m)
  | .host =>
    let host := δ.host.exoticBody h.contexts o c m
    match c.flavor with
    | .immutablePrototype => agrees (ordinaryReference o c m) ∨ agrees host
    | _ => agrees host
  | _ => agrees ((ecmaDispatch r opts δ.host δ.sortPolicy).body h.contexts o c m)

/-- Obligations for the internal method table. Callability is mandatory
on constructors even if Construct always throws. The support predicate
describes which uses an implementation explicitly does not support. -/
structure MethodTable (r : Realm) (opts : ScriptSyntax.Options) (δ : Dispatch) (h : Heap)
    (o : ObjectId) (c : Cell) (unsupported : {α : Type} → Method α → Prop) : Prop where
  live : h.objects o = some c
  constructorCalls : c.constructor = true → c.callable = true
  present : ∀ {α : Type} (m : Method α), hasMethod c m = true →
    ∃ body, δ.body h.contexts o c m = some body ∧
      (unsupported m → unsupportedExoticUse δ h o m) ∧
      (¬ unsupported m → prescribed r opts δ h o c m body)

/-- Ordinary object slots survive every method, including a call on
some other target that invokes user code. This condition can equally be
imposed on alternative interfaces exposing the same functionality. -/
def ordinaryTransition (h h' : Heap) : Prop :=
  ∀ o c, h.objects o = some c → ordinary c = true →
    ∃ c', h'.objects o = some c' ∧ family c' = family c ∧ Preserves c.base c'.base

end Ecma262.Runtime.Invariants

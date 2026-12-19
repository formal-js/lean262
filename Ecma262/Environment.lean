module

public import Ecma262.Values

@[expose] public section

namespace Ecma262

structure EnvId where
  id : Nat
  deriving DecidableEq

structure PrivateName where
  id : Nat
  description : JSString
  deriving DecidableEq

inductive ReferenceBase where
  | unresolved (name : JSString)
  | binding (env : EnvId) (name : JSString)
  | property (base : Value) (name : Value ⊕ PrivateName) (receiver : Option Value)
structure Reference where
  base : ReferenceBase
  strict : Bool

namespace Reference
def isProperty (r : Reference) : Bool := match r.base with
  | .property .. => true | _ => false
def isUnresolvable (r : Reference) : Bool := match r.base with
  | .unresolved _ => true | _ => false
def isSuper (r : Reference) : Bool := match r.base with
  | .property _ _ (some _) => true | _ => false
def isPrivate (r : Reference) : Bool := match r.base with
  | .property _ (.inr _) _ => true | _ => false
def getThisValue (r : Reference) (h : r.isProperty) : Value :=
  match hb : r.base with
  | .property base _ receiver => receiver.getD base
  | .binding .. | .unresolved .. => by simp [isProperty, hb] at h
end Reference

structure DisposableResource where
  value : Option ObjectId
  asyncDispose : Bool
  method : Option ObjectId
  missing : method = none → value = none ∧ asyncDispose

inductive BindingKind where
  | mutableBinding (deletable : Bool)
  | immutableBinding (strict : Bool)
  deriving DecidableEq
structure Binding where
  kind : BindingKind
  value : Option Value
  deriving DecidableEq

structure Declarative where
  outer : Option EnvId
  bindings : JSString → Option Binding
  resources : List DisposableResource
  isCatch : Bool := false
namespace Declarative
def create (outer : Option EnvId) : Declarative := ⟨outer, fun _ => none, [],false⟩
def hasBinding (e : Declarative) (name : JSString) := (e.bindings name).isSome
def put (e : Declarative) (name : JSString) (b : Option Binding) :=
  { e with bindings := fun n => if n = name then b else e.bindings n }

def createMutable (e : Declarative) (name : JSString) (deletable : Bool)
    (_ : e.bindings name = none) := e.put name (some ⟨.mutableBinding deletable, none⟩)
def createImmutable (e : Declarative) (name : JSString) (strict : Bool)
    (_ : e.bindings name = none) := e.put name (some ⟨.immutableBinding strict, none⟩)
def initializeBinding (e : Declarative) (name : JSString) (v : Value) {k : BindingKind}
    (_ : e.bindings name = some ⟨k,none⟩) := e.put name (some ⟨k,some v⟩)

def setMutable (e : Declarative) (name : JSString) (v : Value) (strict : Bool) :
    Result Declarative :=
  match e.bindings name with
  | none => if strict then .error .referenceError
            else .ok (e.put name (some ⟨.mutableBinding true, some v⟩))
  | some ⟨_,none⟩ => .error .referenceError
  | some ⟨.mutableBinding d,some _⟩ => .ok (e.put name (some ⟨.mutableBinding d,some v⟩))
  | some ⟨.immutableBinding s,some _⟩ => if s || strict then .error .typeError else .ok e

def get (e : Declarative) (name : JSString) (_strict : Bool) (h : e.hasBinding name) :
    Result Value :=
  match (e.bindings name).get h with
  | ⟨_,none⟩ => .error .referenceError
  | ⟨_,some v⟩ => .ok v

def delete (e : Declarative) (name : JSString) (h : e.hasBinding name) : Bool × Declarative :=
  match ((e.bindings name).get h).kind with
  | .mutableBinding true => (true, e.put name none)
  | _ => (false, e)

def hasThis (_ : Declarative) := false
def hasSuper (_ : Declarative) := false
def withBaseObject (_ : Declarative) := Value.undefined

theorem tdz_write (e : Declarative) (name : JSString) (k : BindingKind)
    (h : e.bindings name = some ⟨k,none⟩) (strict : Bool) (v : Value) :
    e.setMutable name v strict = .error .referenceError := by simp [setMutable,h]

theorem tdz_read (e : Declarative) (name : JSString) (k : BindingKind)
    (h : e.bindings name = some ⟨k,none⟩) (strict : Bool) (has : e.hasBinding name) :
    e.get name strict has = .error .referenceError := by simp [get,h]

theorem initialized_read (e : Declarative) (name : JSString) (k : BindingKind)
    (h : e.bindings name = some ⟨k,none⟩) (strict : Bool) (v : Value) :
    (e.initializeBinding name v h).get name strict (by simp [initializeBinding, put, hasBinding]) = .ok v := by
  simp [initializeBinding,get,put]
end Declarative

inductive ThisBinding where
  | lexical | uninitialized | initialized (v : Value)
  deriving DecidableEq
structure FunctionEnv extends Declarative where
  functionObject : ObjectId
  thisBinding : ThisBinding
  newTarget : Option ObjectId

namespace FunctionEnv
def create (fn : ObjectId) (lexical : Bool) (scope : EnvId) (target : Option ObjectId) : FunctionEnv :=
  ⟨Declarative.create (some scope), fn, if lexical then .lexical else .uninitialized, target⟩
def hasThis (e : FunctionEnv) := e.thisBinding != .lexical
def hasSuper (e : FunctionEnv) (home : ObjectId → Option ObjectId) :=
  e.hasThis && (home e.functionObject).isSome
def bindThis (e : FunctionEnv) (v : Value) (_ : e.hasThis) : Result FunctionEnv :=
  if e.thisBinding = .uninitialized then .ok { e with thisBinding := .initialized v }
  else .error .referenceError
def getThis (e : FunctionEnv) (_ : e.hasThis) : Result Value :=
  match e.thisBinding with
  | .initialized v => .ok v
  | _ => .error .referenceError

theorem cannot_rebind (e e' : FunctionEnv) (v v' : Value) (h h')
    (ok : e.bindThis v h = .ok e') : e'.bindThis v' h' = .error .referenceError := by
  unfold bindThis at ok
  split at ok
  · cases ok; simp [bindThis]
  · contradiction
end FunctionEnv

structure ObjectEnv where
  object : ObjectId
  isWith : Bool
  outer : Option EnvId
def ObjectEnv.withBaseObject (e : ObjectEnv) :=
  if e.isWith then Value.object e.object else .undefined
def ObjectEnv.hasThis (_ : ObjectEnv) := false
def ObjectEnv.hasSuper (_ : ObjectEnv) := false

structure GlobalEnv where
  object : ObjectEnv
  declarative : Declarative
  thisValue : ObjectId
def GlobalEnv.create (obj thisValue : ObjectId) : GlobalEnv :=
  ⟨⟨obj,false,none⟩, Declarative.create none, thisValue⟩
def GlobalEnv.hasThis (_ : GlobalEnv) := true
def GlobalEnv.getThis (g : GlobalEnv) := Value.object g.thisValue
def GlobalEnv.hasSuper (_ : GlobalEnv) := false
def GlobalEnv.withBaseObject (_ : GlobalEnv) := Value.undefined

inductive PrivateEnv where
  | root
  | scope (outer : PrivateEnv) (names : List PrivateName)
def PrivateEnv.create (outer : PrivateEnv) := scope outer []
def PrivateEnv.resolve (name : JSString) : PrivateEnv → Option PrivateName
  | .root => none
  | .scope outer names => names.find? (·.description == name) <|> resolve name outer
structure ModuleId where
  id : Nat
  deriving DecidableEq

structure IndirectBinding where
  targetModule : ModuleId
  targetName : JSString

structure ModuleEnv extends Declarative where
  imports : JSString → Option IndirectBinding

def ModuleEnv.create (outer : EnvId) : ModuleEnv :=
  ⟨Declarative.create (some outer), fun _ => none⟩

def ModuleEnv.hasBinding (m : ModuleEnv) (name : JSString) :=
  (m.imports name).isSome || m.toDeclarative.hasBinding name

def ModuleEnv.createImportBinding (m : ModuleEnv) (name : JSString)
    (target : ModuleId) (targetName : JSString) (_ : m.hasBinding name = false) : ModuleEnv :=
  {m with imports := fun n => if n = name then some ⟨target,targetName⟩ else m.imports n}

inductive Environment where
  | declarative (d : Declarative)
  | object (o : ObjectEnv)
  | function (f : FunctionEnv)
  | global (g : GlobalEnv)
  | module (m : ModuleEnv)

def Environment.outer : Environment → Option EnvId
  | .declarative d => d.outer
  | .object o => o.outer
  | .function f => f.outer
  | .global _ => none
  | .module m => m.outer

def Environment.hasThis : Environment → Bool
  | .function f => f.hasThis
  | .global _ | .module _ => true
  | _ => false

def Environment.withBaseObject : Environment → Value
  | .object o => o.withBaseObject
  | _ => .undefined

end Ecma262

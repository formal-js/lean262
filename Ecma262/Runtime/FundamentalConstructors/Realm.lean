module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors
open StandardObjects RealmAudit RealmStages

inductive Kind where
  | object | function | boolean | symbol
  deriving DecidableEq

def Kind.intrinsic : Kind → Intrinsic
  | .object => .Object
  | .function => .Function
  | .boolean => .Boolean
  | .symbol => .Symbol

def Kind.ctor (k : Kind) (r : Realm) : ObjectId := k.intrinsic.get r

def Kind.proto (k : Kind) (r : Realm) : ObjectId :=
  match k with
  | .object => r.objectProto
  | .function => r.functionProto
  | .boolean => r.booleanProto
  | .symbol => r.symbolProto

def Kind.name : Kind → JSString
  | .object => lit "Object"
  | .function => lit "Function"
  | .boolean => lit "Boolean"
  | .symbol => lit "Symbol"

def Kind.arity : Kind → Nat
  | .symbol => 0
  | _ => 1

def Kind.code : Kind → Builtin
  | .object => .objectCtor
  | .function => .functionCtor
  | .boolean => .booleanCtor
  | .symbol => .symbolCtor

theorem intrinsic_binding (k : Kind) (r : Realm) :
    k.intrinsic.binding r = (k.name,k.ctor r) ∧ k.intrinsic.globalName = some k.name := by
  cases k <;> exact ⟨rfl,rfl⟩

/-- Data observed in a single heap after SetDefaultGlobalBindings.
Check the actual built-in implementation, in addition to the function
metadata. Matching the name and length would not determine behaviour. -/
def Properties (r : Realm) (h : Heap) (k : Kind) (c : Cell) : Prop :=
  c.callable = true ∧ c.constructor = true ∧ c.base.extensible = true ∧
  c.initialName = some k.name ∧ c.base.prototype = some r.functionProto ∧
  c.base.own (key "name") = some (metadata (.string k.name)) ∧
  c.base.own lengthKey = some (metadata (.number (.ofInt k.arity))) ∧
  c.base.own (key "prototype") = some (constant.data (.object (k.proto r))) ∧
  own h (k.proto r) (key "constructor") = some (Attributes.data {} (.object (k.ctor r))) ∧
  own h r.globalObject (.str k.name) = some (Attributes.data {} (.object (k.ctor r)))

instance (r : Realm) (h : Heap) (k : Kind) (c : Cell) : Decidable (Properties r h k c) := by
  unfold Properties
  infer_instance

structure Installed (r : Realm) (h : Heap) (k : Kind) : Prop where
  present : ∃ c, h.objects (k.ctor r) = some c ∧ c.realm = some r ∧
    c.flavor = .builtin k.code ∧ Properties r h k c

private def mark : Flavor → Option Kind
  | .builtin .objectCtor => some .object
  | .builtin .functionCtor => some .function
  | .builtin .booleanCtor => some .boolean
  | .builtin .symbolCtor => some .symbol
  | _ => none

private theorem marked {fl : Flavor} {k : Kind} (ok : mark fl = some k) :
    fl = .builtin k.code := by
  unfold mark at ok
  split at ok <;> cases ok <;> rfl

def verify (r : Realm) (h : Heap) : Bool :=
  [Kind.object,.function,.boolean,.symbol].all fun k =>
    (h.objects (k.ctor r)).any fun c => decide (mark c.flavor = some k ∧ Properties r h k c)

theorem sound {r : Realm} {h : Heap} (owners : Index.AllOwned r h)
    (ok : verify r h = true) (k : Kind) : Installed r h k := by
  have row := List.all_eq_true.mp ok k (by cases k <;> simp)
  cases found : h.objects (k.ctor r) with
  | none => simp [found] at row
  | some c =>
    simp only [found,Option.any_some,decide_eq_true_eq] at row
    exact ⟨c,found,owners _ c found row.2.1,marked row.1,row.2⟩

/-- Run the same verified initialization plan used by the standard
intrinsics audit. Use its final snapshot for the behavioural checks. -/
def inspect (r : Realm) (s : State) : Option Bool :=
  ((Index.plan r).run (Index.start s)).bind fun (_,a) =>
    ((Index.globalPlan r).run a).map fun (_,b) => verify r (Index.state b).heap

theorem inspect_eq (r : Realm) (s : State) :
    inspect r s = (checkpoints r s {} .concurrent).map (fun (_,b) => verify r b.heap) := by
  have first := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at first
  unfold inspect checkpoints runRest
  rw [← first]
  cases (Index.plan r).run (Index.start s) with
  | none => rfl
  | some pair =>
    obtain ⟨_,a⟩ := pair
    simp only [Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (Index.globalPlan r).agree]
    cases (Index.globalPlan r).run a <;> rfl

end Ecma262.Runtime.FundamentalConstructors

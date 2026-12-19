module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakConstructors
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Family
  | ref | registry
  deriving DecidableEq

namespace Family
def kind : Family → WeakKind
  | .ref => .ref
  | .registry => .registry

def intrinsic : Family → Intrinsic
  | .ref => .WeakRef
  | .registry => .FinalizationRegistry

def ctor (k : Family) (r : Realm) := r.weakConstructor k.kind
def proto (k : Family) (r : Realm) := r.weakProto k.kind
def name (k : Family) := k.kind.name

theorem intrinsic_id (k : Family) (r : Realm) :
    k.intrinsic.binding r = (k.name,k.ctor r) ∧
    k.intrinsic.globalName = some k.name ∧ k.kind.arity = 1 := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩
end Family

structure Entry (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (name : JSString) (arity : Nat) (ctor : Bool) : Prop where
  live : ∃ c, h.objects o = some c ∧ c.realm = some r ∧ c.flavor = .builtin op ∧
    c.callable = true ∧ c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity)))

structure MethodAt (r : Realm) (h : Heap) (k : Family) (name : JSString)
    (arity : Nat) (op : WeakMethod) : Prop where
  linked : ∃ o, own h (k.proto r) (.str name) = some (Attributes.data {} (.object o)) ∧
    Entry r h o (.weak op) name arity false

/-- The constructor-backlink switch affects only WeakRef.prototype.
The default host includes the property. -/
def back (r : Realm) (k : Family) (includeRef : Bool) :=
  if weakConstructorPresent r.browser includeRef k.kind then
    some (Attributes.data {} (.object (k.ctor r))) else none

structure Record (r : Realm) (h : Heap) (k : Family) (includeRef : Bool) : Prop where
  ctor : Entry r h (k.ctor r) (.weakCtor k.kind) k.name 1 true
  global : own h r.globalObject (.str k.name) = some (Attributes.data {} (.object (k.ctor r)))
  forward : own h (k.ctor r) (key "prototype") = some (constant.data (.object (k.proto r)))
  backward : own h (k.proto r) (key "constructor") = back r k includeRef
  tag : own h (k.proto r) (.sym r.tagSymbol) = some (readOnly.data (.string k.name))
  ordinary : ∃ c, h.objects (k.proto r) = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧
    c.weakRefTarget = none ∧ c.finalization = none ∧ c.undefinedSlots = []
  methods : ∀ row ∈ weakMethods k.kind, MethodAt r h k row.1 row.2.1 row.2.2

def Installed (r : Realm) (h : Heap) := ∀ k, Record r h k true

private def marker : Flavor → Option (WeakKind ⊕ WeakMethod)
  | .builtin (.weakCtor k) => some (.inl k)
  | .builtin (.weak op) => some (.inr op)
  | _ => none

private def implementation : WeakKind ⊕ WeakMethod → Builtin
  | .inl k => .weakCtor k
  | .inr op => .weak op

private def entry (r : Realm) (h : Heap) (o : ObjectId) (op : WeakKind ⊕ WeakMethod)
    (name : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => decide (marker c.flavor = some op ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def methodAt (r : Realm) (h : Heap) (k : Family) (row : JSString × Nat × WeakMethod) :=
  match own h (k.proto r) (.str row.1) with
  | some ⟨.data (.object o) true,false,true⟩ => entry r h o (.inr row.2.2) row.1 row.2.1 false
  | _ => false

def verifyFor (r : Realm) (h : Heap) (includeRef : Bool) :=
  [Family.ref,.registry].all fun k =>
    entry r h (k.ctor r) (.inl k.kind) k.name 1 true &&
    decide (own h r.globalObject (.str k.name) = some (Attributes.data {} (.object (k.ctor r))) ∧
      own h (k.ctor r) (key "prototype") = some (constant.data (.object (k.proto r))) ∧
      own h (k.proto r) (key "constructor") = back r k includeRef ∧
      own h (k.proto r) (.sym r.tagSymbol) = some (readOnly.data (.string k.name))) &&
    ((h.objects (k.proto r)).any fun c =>
      match c.flavor with
      | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
          c.weakRefTarget.isNone && c.finalization.isNone && c.undefinedSlots.isEmpty
      | _ => false) &&
    (weakMethods k.kind).all (methodAt r h k)

def verify (r : Realm) (h : Heap) := verifyFor r h true

variable {r : Realm} {h : Heap}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o op name arity ctor = true) :
    Entry r h o (implementation op) name arity ctor := by
  cases found : h.objects o with
  | none => simp [entry,found] at ok
  | some c =>
    simp only [entry,found,Option.any_some,decide_eq_true_eq] at ok
    obtain ⟨mark,callable,rest⟩ := ok
    refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

theorem soundFor (owners : RealmAudit.Index.AllOwned r h)
    (ok : verifyFor r h includeRef = true) (k : Family) : Record r h k includeRef := by
  have row := List.all_eq_true.mp ok k (by cases k <;> simp)
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at row
  obtain ⟨⟨⟨ctor,global,forward,backward,tag⟩,ordinary⟩,methods⟩ := row
  refine ⟨entry_sound owners ctor,global,forward,backward,tag,?_,?_⟩
  · cases found : h.objects (k.proto r) with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some] at ordinary
      split at ordinary <;> try contradiction
      simp at ordinary
      exact ⟨c,rfl,by assumption,ordinary.1.1.1.1,ordinary.1.1.1.2,
        ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · intro row member
    have yes := List.all_eq_true.mp methods row member
    unfold methodAt at yes
    split at yes <;> try contradiction
    exact ⟨_,by assumption,entry_sound owners yes⟩

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := soundFor owners ok

end Ecma262.Runtime.WeakConstructors

module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectPublic
open StandardObjects WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

deriving instance DecidableEq for ObjectMethod, ObjectProtoMethod

inductive Op where
  | ctor (op : ObjectMethod)
  | proto (op : ObjectProtoMethod)
  deriving DecidableEq

def Op.holder (r : Realm) : Op → ObjectId
  | .ctor _ => r.objectConstructor
  | .proto _ => r.objectProto

def Op.code : Op → Builtin
  | .ctor m => .objectStatic m
  | .proto m => .objectProto m

def Op.label : Op → JSString
  | .ctor .assign => lit "assign"
  | .ctor .create => lit "create"
  | .ctor .defineProperties => lit "defineProperties"
  | .ctor .defineProperty => lit "defineProperty"
  | .ctor .entries => lit "entries"
  | .ctor .freeze => lit "freeze"
  | .ctor .fromEntries => lit "fromEntries"
  | .ctor .getOwnPropertyDescriptor => lit "getOwnPropertyDescriptor"
  | .ctor .getOwnPropertyDescriptors => lit "getOwnPropertyDescriptors"
  | .ctor .getOwnPropertyNames => lit "getOwnPropertyNames"
  | .ctor .getOwnPropertySymbols => lit "getOwnPropertySymbols"
  | .ctor .getPrototypeOf => lit "getPrototypeOf"
  | .ctor .groupBy => lit "groupBy"
  | .ctor .hasOwn => lit "hasOwn"
  | .ctor .is => lit "is"
  | .ctor .isExtensible => lit "isExtensible"
  | .ctor .isFrozen => lit "isFrozen"
  | .ctor .isSealed => lit "isSealed"
  | .ctor .keys => lit "keys"
  | .ctor .preventExtensions => lit "preventExtensions"
  | .ctor .seal => lit "seal"
  | .ctor .setPrototypeOf => lit "setPrototypeOf"
  | .ctor .values => lit "values"
  | .proto .hasOwnProperty => lit "hasOwnProperty"
  | .proto .isPrototypeOf => lit "isPrototypeOf"
  | .proto .propertyIsEnumerable => lit "propertyIsEnumerable"
  | .proto .toLocaleString => lit "toLocaleString"
  | .proto .toString => lit "toString"
  | .proto .valueOf => lit "valueOf"
  | .proto .defineGetter => lit "__defineGetter__"
  | .proto .defineSetter => lit "__defineSetter__"
  | .proto .lookupGetter => lit "__lookupGetter__"
  | .proto .lookupSetter => lit "__lookupSetter__"
  | .proto .getProto => lit "get __proto__"
  | .proto .setProto => lit "set __proto__"

def Op.arity : Op → Nat
  | .ctor .defineProperty => 3
  | .ctor .assign | .ctor .create | .ctor .defineProperties | .ctor .groupBy
  | .ctor .getOwnPropertyDescriptor | .ctor .hasOwn | .ctor .is | .ctor .setPrototypeOf
  | .proto .defineGetter | .proto .defineSetter => 2
  | .proto .toLocaleString | .proto .toString | .proto .valueOf | .proto .getProto => 0
  | _ => 1

/-- The required data-property methods. The two legacy feature groups
have separate host choices and the legacy accessor is not a data property. -/
def Op.required : Op → Bool
  | .proto .getProto | .proto .setProto | .proto .defineGetter | .proto .defineSetter
  | .proto .lookupGetter | .proto .lookupSetter => false
  | _ => true

def Op.all : List Op :=
  [.ctor .assign,.ctor .create,.ctor .defineProperties,.ctor .defineProperty,.ctor .entries,
   .ctor .freeze,.ctor .fromEntries,.ctor .getOwnPropertyDescriptor,.ctor .getOwnPropertyDescriptors,
   .ctor .getOwnPropertyNames,.ctor .getOwnPropertySymbols,.ctor .getPrototypeOf,.ctor .groupBy,
   .ctor .hasOwn,.ctor .is,.ctor .isExtensible,.ctor .isFrozen,.ctor .isSealed,.ctor .keys,
   .ctor .preventExtensions,.ctor .seal,.ctor .setPrototypeOf,.ctor .values,
   .proto .hasOwnProperty,.proto .isPrototypeOf,.proto .propertyIsEnumerable,
   .proto .toLocaleString,.proto .toString,.proto .valueOf]

theorem Op.complete (op : Op) : op ∈ all ↔ op.required = true := by
  cases op with
  | ctor m => cases m <;> decide
  | proto m => cases m <;> decide

def Link (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) :=
  own h (op.holder r) (.str op.label) = some (Attributes.data {} (.object fn)) ∧
    Entry r h fn op.code op.label op.arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  constructor : ∃ c, h.objects r.objectConstructor = some c ∧ c.flavor = .builtin .objectCtor
  prototype : ∃ c, h.objects r.objectProto = some c ∧ c.flavor = .immutablePrototype ∧
    c.typedArray = none
  methods : ∀ op : Op, op.required = true → ∃ fn, Link r h op fn

private def tag : Flavor → Option Op
  | .builtin (.objectStatic m) => some (.ctor m)
  | .builtin (.objectProto m) => some (.proto m)
  | _ => none

private theorem tag_eq (ok : tag f = some op) : f = .builtin op.code := by
  unfold tag at ok
  split at ok <;> cases ok <;> rfl

private def member (r : Realm) (h : Heap) (op : Op) : Bool :=
  match own h (op.holder r) (.str op.label) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun (c : Cell) =>
      decide (tag c.flavor = some op ∧ c.callable = true ∧ c.constructor = false ∧
        c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string op.label)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  ((h.objects r.objectConstructor).any fun c =>
    match c.flavor with | .builtin .objectCtor => true | _ => false) &&
  ((h.objects r.objectProto).any fun c =>
    match c.flavor with | .immutablePrototype => c.typedArray.isNone | _ => false) &&
  Op.all.all (member r h)

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,Option.any_eq_true] at ok
  obtain ⟨⟨⟨ctor,found,a⟩,⟨p,atP,b⟩⟩,all⟩ := ok
  refine ⟨⟨_,found,?_⟩,⟨_,atP,?_⟩,?_⟩
  · split at a <;> solve | contradiction | assumption
  · split at b <;> try contradiction
    exact ⟨by assumption,Option.isNone_iff_eq_none.mp b⟩
  intro op req
  have pass := List.all_eq_true.mp all op ((Op.complete op).mpr req)
  unfold member at pass
  split at pass <;> try contradiction
  rename_i fn desc
  simp only [Option.any_eq_true,decide_eq_true_eq] at pass
  obtain ⟨f,seen,code,callable,rest⟩ := pass
  exact ⟨_,desc,f,seen,owners _ _ seen callable,tag_eq code,callable,rest⟩

theorem Installed.set_fresh {r : Realm} {h : Heap} {o : ObjectId} (ins : Installed r h)
    (fresh : h.objects o = none) (d : Cell) : Installed r (h.set o d) := by
  have same {a : ObjectId} {cell : Cell} (live : h.objects a = some cell) :
      (h.set o d).objects a = some cell := by
    have ne : a ≠ o := by rintro rfl; rw [live] at fresh; contradiction
    exact (Heap.get_other _ _ _ _ ne).trans live
  obtain ⟨ctor,seen,shape⟩ := ins.constructor
  obtain ⟨proto,atProto,plain⟩ := ins.prototype
  refine ⟨⟨_,same seen,shape⟩,⟨_,same atProto,plain⟩,?_⟩
  intro op required
  obtain ⟨fn,link,entry⟩ := ins.methods op required
  obtain ⟨cell,atFn,rest⟩ := entry.live
  refine ⟨fn,?_,⟨cell,same atFn,rest⟩⟩
  cases op <;> simp only [StandardObjects.own,Op.holder,same seen,same atProto,seen,atProto]
    at link ⊢ <;> exact link

end Ecma262.Runtime.ObjectPublic

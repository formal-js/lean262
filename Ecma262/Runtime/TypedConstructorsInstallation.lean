module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! TypedArray Objects and The TypedArray Constructors, pinned table at
41921, concrete constructor and prototype descriptors at 43425–43467. -/
namespace Ecma262.Runtime.TypedConstructors
open StandardObjects Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def intrinsic : Element → Intrinsic
  | .i8 => .Int8Array
  | .u8 => .Uint8Array
  | .clamped => .Uint8ClampedArray
  | .i16 => .Int16Array
  | .u16 => .Uint16Array
  | .i32 => .Int32Array
  | .u32 => .Uint32Array
  | .i64 => .BigInt64Array
  | .u64 => .BigUint64Array
  | .float .binary16 => .Float16Array
  | .float .binary32 => .Float32Array
  | .float .binary64 => .Float64Array

theorem intrinsic_id (t : Element) (r : Realm) :
    (intrinsic t).binding r = (typedArrayName t,r.typedConstructor t) ∧
    (intrinsic t).globalName = some (typedArrayName t) := by
  cases t with
  | float f => cases f <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem listed (t : Element) : t ∈ Element.all := by
  cases t with | float f => cases f <;> decide | _ => decide

/-- Every row identifies the concrete name, byte width, content type and
integer signedness. Floating rows use IEEE encoding rather than an integer
conversion. -/
theorem table :
    (Element.all.map fun t => (t,t.name,t.size,t.big,t.unsigned)) =
      [(.i8,"Int8Array",1,false,false),(.u8,"Uint8Array",1,false,true),
       (.clamped,"Uint8ClampedArray",1,false,true),
       (.i16,"Int16Array",2,false,false),(.u16,"Uint16Array",2,false,true),
       (.i32,"Int32Array",4,false,false),(.u32,"Uint32Array",4,false,true),
       (.i64,"BigInt64Array",8,true,false),(.u64,"BigUint64Array",8,true,true),
       (.float .binary16,"Float16Array",2,false,false),
       (.float .binary32,"Float32Array",4,false,false),
       (.float .binary64,"Float64Array",8,false,false)] ∧
    Element.all.Nodup ∧ (Element.all.map typedArrayName).Nodup := by
  exact ⟨rfl,by decide,by decide +kernel⟩

def bytes (t : Element) := constant.data (.number (.ofInt t.size))

structure Record (r : Realm) (h : Heap) (t : Element) : Prop where
  constructor : ∃ c, h.objects (r.typedConstructor t) = some c ∧ c.realm = some r ∧
    c.flavor = .builtin (.typedArrayCtor (some t)) ∧ c.callable = true ∧ c.constructor = true ∧
    c.base.prototype = some r.typedArrayConstructor ∧
    c.base.own (key "name") = some (metadata (.string (typedArrayName t))) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt 3)))
  global : own h r.globalObject (.str (typedArrayName t)) =
    some (Attributes.data {} (.object (r.typedConstructor t)))
  forward : own h (r.typedConstructor t) (key "prototype") =
    some (constant.data (.object (r.typedProto t)))
  backward : own h (r.typedProto t) (key "constructor") =
    some (Attributes.data {} (.object (r.typedConstructor t)))
  ordinary : ∃ c, h.objects (r.typedProto t) = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.typedArrayProto ∧
    c.buffer = none ∧ c.undefinedSlots = []
  ctorBytes : own h (r.typedConstructor t) (key "BYTES_PER_ELEMENT") = some (bytes t)
  protoBytes : own h (r.typedProto t) (key "BYTES_PER_ELEMENT") = some (bytes t)

def Installed (r : Realm) (h : Heap) := ∀ t, Record r h t

private def verifyRow (r : Realm) (h : Heap) (t : Element) :=
  ((h.objects (r.typedConstructor t)).any fun c =>
    match c.flavor with
    | .builtin (.typedArrayCtor (some u)) =>
      decide (u = t ∧ c.callable = true ∧ c.constructor = true ∧
        c.base.prototype = some r.typedArrayConstructor ∧
        c.base.own (key "name") = some (metadata (.string (typedArrayName t))) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt 3))))
    | _ => false) &&
  ((h.objects (r.typedProto t)).any fun c =>
    match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.typedArrayProto) &&
        c.buffer.isNone && c.undefinedSlots.isEmpty
    | _ => false) &&
  decide (own h r.globalObject (.str (typedArrayName t)) =
      some (Attributes.data {} (.object (r.typedConstructor t))) ∧
    own h (r.typedConstructor t) (key "prototype") = some (constant.data (.object (r.typedProto t))) ∧
    own h (r.typedProto t) (key "constructor") =
      some (Attributes.data {} (.object (r.typedConstructor t))) ∧
    own h (r.typedConstructor t) (key "BYTES_PER_ELEMENT") = some (bytes t) ∧
    own h (r.typedProto t) (key "BYTES_PER_ELEMENT") = some (bytes t))

def verify (r : Realm) (h : Heap) : Bool := Element.all.all (verifyRow r h)

variable {r : Realm} {h : Heap} {s t : Element}

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  intro t
  have row := List.all_eq_true.mp ok t (listed t)
  simp only [verifyRow,Bool.and_eq_true_iff,Option.any_eq_true,decide_eq_true_eq] at row
  obtain ⟨⟨⟨c,live,ctor⟩,⟨p,found,ordinary⟩⟩,name,forward,back,cb,pb⟩ := row
  refine ⟨?_,name,forward,back,?_,cb,pb⟩
  · split at ctor <;> try contradiction
    simp only [decide_eq_true_eq] at ctor
    obtain ⟨rfl,callable,rest⟩ := ctor
    exact ⟨c,live,owners _ _ live callable,by assumption,callable,rest⟩
  · split at ordinary <;> try contradiction
    simp at ordinary
    exact ⟨p,found,by assumption,ordinary.1.1.1,ordinary.1.1.2,ordinary.1.2,ordinary.2⟩

theorem constructor_injective (installed : Installed r h)
    (eq : r.typedConstructor s = r.typedConstructor t) : s = t := by
  obtain ⟨c,live,_,tag,_⟩ := (installed s).constructor
  obtain ⟨d,there,_,code,_⟩ := (installed t).constructor
  rw [eq,there] at live
  cases live
  rw [tag] at code
  cases code
  rfl

theorem prototype_injective (installed : Installed r h)
    (eq : r.typedProto s = r.typedProto t) : s = t := by
  have link := (installed s).backward
  rw [eq,(installed t).backward] at link
  apply constructor_injective installed
  simpa [Attributes.data] using link.symm

theorem separate (installed : Installed r h) : r.typedConstructor s ≠ r.typedProto t := by
  obtain ⟨c,live,_,tag,_⟩ := (installed s).constructor
  obtain ⟨d,there,ordinary,_⟩ := (installed t).ordinary
  intro eq
  rw [eq,there] at live
  cases live
  rw [tag] at ordinary
  contradiction

end Ecma262.Runtime.TypedConstructors

module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open StandardObjects
open WeakConstructors (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def static : Uint8Method → Bool
  | .fromBase64 | .fromHex => true
  | _ => false

def target (r : Realm) (t : Buffer.Element) (ctor : Bool) :=
  if ctor then r.typedConstructor t else r.typedProto t

theorem catalog (op : Uint8Method) :
    (op ∈ Uint8Method.staticMethods ↔ static op = true) ∧
    (op ∈ Uint8Method.methods ↔ static op = false) ∧
    (op.arity = if op = .toHex ∨ op = .toBase64 then 0 else 1) := by
  cases op <;> decide

def property (r : Realm) (h : Heap) (t : Buffer.Element) (ctor : Bool) (op : Uint8Method) :=
  own h (target r t ctor) (.str op.name)

structure Method (r : Realm) (h : Heap) (op : Uint8Method) : Prop where
  linked : ∃ fn, property r h .u8 (static op) op = some (Attributes.data {} (.object fn)) ∧
    Entry r h fn (.uint8 op) op.name op.arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  present : ∀ op, Method r h op
  absent : ∀ t ctor op, t ≠ .u8 ∨ ctor ≠ static op → property r h t ctor op = none
  common : ∀ op : Uint8Method, own h r.typedArrayConstructor (.str op.name) = none ∧
    own h r.typedArrayProto (.str op.name) = none

private def marker : Flavor → Option Uint8Method
  | .builtin (.uint8 op) => some op
  | _ => none

private def entry (r : Realm) (h : Heap) (op : Uint8Method) :=
  match property r h .u8 (static op) op with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun (c : Cell) => decide (marker c.flavor = some op ∧ c.callable = true ∧
      c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
      c.base.own (key "name") = some (metadata (.string op.name)) ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  (Uint8Method.staticMethods ++ Uint8Method.methods).all fun op =>
    entry r h op &&
      (Buffer.Element.all.all fun t => [true,false].all fun ctor =>
        decide (t = .u8 ∧ ctor = static op) || (property r h t ctor op).isNone) &&
      (own h r.typedArrayConstructor (.str op.name)).isNone &&
      (own h r.typedArrayProto (.str op.name)).isNone

variable {r : Realm} {h : Heap}

private theorem method_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h op = true) : Method r h op := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i fn desc
  cases found : h.objects fn with
  | none => simp [found] at ok
  | some c =>
    simp only [found,Option.any_some,decide_eq_true_eq] at ok
    obtain ⟨mark,callable,rest⟩ := ok
    refine ⟨fn,desc,c,found,owners _ _ found callable,?_,callable,rest⟩
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  have row (op : Uint8Method) := List.all_eq_true.mp ok op (by cases op <;> decide)
  simp only [Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at row
  refine ⟨fun op => method_sound owners (row op).1.1.1,?_,fun op => ⟨(row op).1.2,(row op).2⟩⟩
  intro t ctor op absent
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (row op).1.1.2 t
      (by cases t <;> first | decide | (rename_i f; cases f <;> decide))) ctor (by cases ctor <;> decide)
  simp only [Bool.or_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at checked
  exact checked.resolve_left fun both => absent.elim (· both.1) (· both.2)

theorem Installed.distinct {one two : Uint8Method} {a b : ObjectId}
    (live : Installed r h) (different : one ≠ two)
    (first : property r h .u8 (static one) one = some (Attributes.data {} (.object a)))
    (second : property r h .u8 (static two) two = some (Attributes.data {} (.object b))) : a ≠ b := by
  obtain ⟨_,p,c,found,_,flavor,_⟩ := live.present one
  obtain ⟨_,q,d,other,_,tag,_⟩ := live.present two
  rw [first] at p; cases p
  rw [second] at q; cases q
  rintro rfl
  cases Option.some.inj (found.symm.trans other)
  cases flavor.symm.trans tag
  contradiction

end Ecma262.Runtime.Uint8Audit

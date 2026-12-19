module

public import Ecma262.Runtime.BufferConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry)
open BufferConstructors (memberProperty visible)

theorem intrinsic_id (r : Realm) (a : SharedAccess) :
    Intrinsic.DataView.binding r = (lit "DataView",r.dataViewConstructor) ∧
    Intrinsic.DataView.globalName = some (lit "DataView") ∧ Intrinsic.DataView ∈ a.bindings := by
  refine ⟨rfl,rfl,?_⟩
  unfold SharedAccess.bindings
  split <;> decide

inductive Code where
  | construct
  | method (op : DataViewMethod)
  deriving DecidableEq

def Code.builtin : Code → Builtin
  | .construct => .dataViewCtor
  | .method op => .dataView op

def identify : Flavor → Option Code
  | .builtin .dataViewCtor => some .construct
  | .builtin (.dataView op) => some (.method op)
  | _ => none

def Member (r : Realm) (h : Heap) (base : ObjectId) (k : Key) (raw : JSString)
    (n : Option Nat) (code : Code) : Prop :=
  ∃ o label, own h base k = some (memberProperty n o) ∧ label.val = visible raw n ∧
    Entry r h o code.builtin label (n.getD 0) false


def arity (op : DataViewMethod) : Option Nat :=
  if DataViewMethod.getters.contains op then none else some op.arity

def table := DataViewMethod.getters ++ DataViewMethod.methods

theorem full (op : DataViewMethod) : op ∈ table := by
  cases op with
  | get k | set k => cases k <;> decide
  | _ => decide

theorem names : table.length = 25 ∧ (table.map DataViewMethod.name).Nodup := by decide +kernel

structure Installed (r : Realm) (h : Heap) : Prop where
  constructor : Entry r h r.dataViewConstructor .dataViewCtor (lit "DataView") 1 true
  global : own h r.globalObject (key "DataView") = some (Attributes.data {} (.object r.dataViewConstructor))
  forward : own h r.dataViewConstructor (key "prototype") = some (constant.data (.object r.dataViewProto))
  backward : own h r.dataViewProto (key "constructor") = some (Attributes.data {} (.object r.dataViewConstructor))
  tag : own h r.dataViewProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "DataView")))
  ordinary : ∃ c, h.objects r.dataViewProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.dataView = none ∧
    c.buffer = none ∧ c.undefinedSlots = []
  methods : ∀ op : DataViewMethod,
    Member r h r.dataViewProto (.str op.name) op.name (arity op) (.method op)

private def entry (r : Realm) (h : Heap) (o : ObjectId) (code : Code)
    (label : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => decide (identify c.flavor = some code ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string label)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def member (r : Realm) (h : Heap) (base : ObjectId) (k : Key) (raw : JSString)
    (n : Option Nat) (code : Code) :=
  let id := match own h base k with
    | some ⟨.data (.object o) _,_,_⟩ | some ⟨.accessor (some o) _,_,_⟩ => some o
    | _ => none
  id.any fun o =>
    if fits : (visible raw n).length < 2^53 then
      decide (own h base k = some (memberProperty n o)) &&
        entry r h o code ⟨visible raw n,fits⟩ (n.getD 0) false
    else false


def verify (r : Realm) (h : Heap) :=
  entry r h r.dataViewConstructor .construct (lit "DataView") 1 true &&
  decide (own h r.globalObject (key "DataView") = some (Attributes.data {} (.object r.dataViewConstructor)) ∧
    own h r.dataViewConstructor (key "prototype") = some (constant.data (.object r.dataViewProto)) ∧
    own h r.dataViewProto (key "constructor") = some (Attributes.data {} (.object r.dataViewConstructor)) ∧
    own h r.dataViewProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "DataView")))) &&
  ((h.objects r.dataViewProto).any fun c =>
    match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
        c.dataView.isNone && c.buffer.isNone && c.undefinedSlots.isEmpty
    | _ => false) &&
  table.all fun op => member r h r.dataViewProto (.str op.name) op.name (arity op) (.method op)

variable {r : Realm} {h : Heap}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o code label len isCtor = true) :
    Entry r h o code.builtin label len isCtor := by
  cases found : h.objects o with
  | none => simp [entry,found] at ok
  | some c =>
    simp only [entry,found,Option.any_some,decide_eq_true_eq] at ok
    obtain ⟨mark,callable,rest⟩ := ok
    refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
    unfold identify at mark
    split at mark <;> cases mark <;> assumption

private theorem member_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : member r h base k raw n code = true) : Member r h base k raw n code := by
  simp only [member,Option.any_eq_true] at ok
  obtain ⟨o,_,yes⟩ := ok
  split at yes <;> try contradiction
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at yes
  exact ⟨o,_,yes.1,rfl,entry_sound owners yes.2⟩


theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨entry,global,forward,backward,tag⟩,ordinary⟩,methods⟩ := ok
  refine ⟨entry_sound owners entry,global,forward,backward,tag,?_,?_⟩
  · cases found : h.objects r.dataViewProto with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some] at ordinary
      split at ordinary <;> try contradiction
      simp at ordinary
      exact ⟨c,rfl,by assumption,ordinary.1.1.1.1,ordinary.1.1.1.2,
        ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · intro op
    exact member_sound owners (List.all_eq_true.mp methods op (full op))

end Ecma262.Runtime.ViewConstructors

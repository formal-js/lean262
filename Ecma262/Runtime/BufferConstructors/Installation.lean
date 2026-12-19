module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry)

def intrinsic (shared : Bool) : Intrinsic := if shared then .SharedArrayBuffer else .ArrayBuffer
def ctor (shared : Bool) (r : Realm) := if shared then r.sharedArrayBufferConstructor else r.arrayBufferConstructor
def proto (shared : Bool) (r : Realm) := if shared then r.sharedArrayBufferProto else r.arrayBufferProto
def name (shared : Bool) := if shared then lit "SharedArrayBuffer" else lit "ArrayBuffer"

theorem intrinsic_id (shared : Bool) (r : Realm) :
    (intrinsic shared).binding r = (name shared,ctor shared r) ∧
    (intrinsic shared).globalName = some (name shared) := by
  cases shared <;> exact ⟨rfl,rfl⟩

theorem exposed (shared : Bool) (access : SharedAccess) :
    intrinsic shared ∈ access.bindings ↔ (shared = false ∨ access.exposed = true) := by
  cases access with
  | concurrent => cases shared <;> decide
  | nonconcurrent showName => cases showName <;> cases shared <;> decide

def globalValue (r : Realm) (shared : Bool) (access : SharedAccess) :=
  if shared && !access.exposed then none else some (Attributes.data {} (.object (ctor shared r)))

inductive Code where
  | construct (shared : Bool)
  | method (op : ArrayBufferMethod)
  | species
  deriving DecidableEq

def Code.builtin : Code → Builtin
  | .construct s => .arrayBufferCtor s
  | .method op => .arrayBuffer op
  | .species => .species

def identify : Flavor → Option Code
  | .builtin (.arrayBufferCtor s) => some (.construct s)
  | .builtin (.arrayBuffer op) => some (.method op)
  | .builtin .species => some .species
  | _ => none

def memberProperty (n : Option Nat) (o : ObjectId) : Property :=
  if n.isSome then Attributes.data {} (.object o) else ⟨.accessor (some o) none,false,true⟩

def visible (raw : JSString) (n : Option Nat) : Units :=
  if n.isSome then raw.val else (lit "get ").val ++ raw.val

def Member (r : Realm) (h : Heap) (base : ObjectId) (k : Key) (raw : JSString)
    (n : Option Nat) (code : Code) : Prop :=
  ∃ o label, own h base k = some (memberProperty n o) ∧ label.val = visible raw n ∧
    Entry r h o code.builtin label (n.getD 0) false

structure Record (r : Realm) (h : Heap) (shared : Bool) (access : SharedAccess) : Prop where
  constructor : Entry r h (ctor shared r) (.arrayBufferCtor shared) (name shared) 1 true
  global : own h r.globalObject (.str (name shared)) = globalValue r shared access
  forward : own h (ctor shared r) (key "prototype") = some (constant.data (.object (proto shared r)))
  backward : own h (proto shared r) (key "constructor") = some (Attributes.data {} (.object (ctor shared r)))
  tag : own h (proto shared r) (.sym r.tagSymbol) = some (readOnly.data (.string (name shared)))
  ordinary : ∃ c, h.objects (proto shared r) = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.buffer = none ∧ c.undefinedSlots = []
  species : Member r h (ctor shared r) (.sym r.speciesSymbol) (lit "[Symbol.species]") none .species
  isView : shared = false → Member r h (ctor shared r) (key "isView") (lit "isView") (some 1) (.method .isView)
  methods : ∀ row ∈ arrayBufferProperties shared,
    Member r h (proto shared r) (.str row.1) row.1 row.2.1 (.method row.2.2)

def Installed (r : Realm) (h : Heap) := ∀ shared, Record r h shared .concurrent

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

def verifyFor (r : Realm) (h : Heap) (access : SharedAccess) :=
  [false,true].all fun s =>
    entry r h (ctor s r) (.construct s) (name s) 1 true &&
    decide (own h r.globalObject (.str (name s)) = globalValue r s access ∧
      own h (ctor s r) (key "prototype") = some (constant.data (.object (proto s r))) ∧
      own h (proto s r) (key "constructor") = some (Attributes.data {} (.object (ctor s r))) ∧
      own h (proto s r) (.sym r.tagSymbol) = some (readOnly.data (.string (name s)))) &&
    ((h.objects (proto s r)).any fun c =>
      match c.flavor with
      | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
          c.buffer.isNone && c.undefinedSlots.isEmpty
      | _ => false) &&
    member r h (ctor s r) (.sym r.speciesSymbol) (lit "[Symbol.species]") none .species &&
    (s || member r h (ctor s r) (key "isView") (lit "isView") (some 1) (.method .isView)) &&
    (arrayBufferProperties s).all fun row =>
      member r h (proto s r) (.str row.1) row.1 row.2.1 (.method row.2.2)

def verify (r : Realm) (h : Heap) := verifyFor r h .concurrent

variable {r : Realm} {h : Heap}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o code label arity isCtor = true) :
    Entry r h o code.builtin label arity isCtor := by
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

theorem soundFor (owners : RealmAudit.Index.AllOwned r h)
    (ok : verifyFor r h access = true) (s : Bool) : Record r h s access := by
  have row := List.all_eq_true.mp ok s (by cases s <;> simp)
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨⟨entry,global,forward,backward,tag⟩,ordinary⟩,species⟩,view⟩,methods⟩ := row
  refine ⟨entry_sound owners entry,global,forward,backward,tag,?_,member_sound owners species,?_,?_⟩
  · cases found : h.objects (proto s r) with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some] at ordinary
      split at ordinary <;> try contradiction
      simp at ordinary
      exact ⟨c,rfl,by assumption,ordinary.1.1.1,ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · intro no
    exact member_sound owners (by simpa only [no,Bool.false_or] using view)
  · intro row inside
    exact member_sound owners (List.all_eq_true.mp methods row inside)

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := soundFor owners ok

end Ecma262.Runtime.BufferConstructors

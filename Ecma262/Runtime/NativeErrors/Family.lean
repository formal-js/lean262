module

public import Ecma262.Runtime.RealmStages

@[expose] public section

namespace Ecma262.Runtime.NativeErrors
open RealmLayout StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The six NativeError headings in the draft. EvalError has its own
constructor but no corresponding internally generated Fault. -/
inductive Kind where
  | eval | range | reference | syntaxError | typeError | uri
  deriving DecidableEq

namespace Kind

def intrinsic : Kind → Intrinsic
  | .eval => .EvalError
  | .range => .RangeError
  | .reference => .ReferenceError
  | .syntaxError => .SyntaxError
  | .typeError => .TypeError
  | .uri => .URIError

def prototype : Kind → Extra
  | .eval => .evalErrorProto
  | .range => .rangeErrorProto
  | .reference => .referenceErrorProto
  | .syntaxError => .syntaxErrorProto
  | .typeError => .typeErrorProto
  | .uri => .uriErrorProto

def error : Kind → ErrorKind
  | .eval => .eval
  | .range => .native .rangeError
  | .reference => .native .referenceError
  | .syntaxError => .native .syntaxError
  | .typeError => .native .typeError
  | .uri => .native .uriError

def fault : Fault → Kind
  | .rangeError => .range
  | .referenceError => .reference
  | .syntaxError => .syntaxError
  | .typeError => .typeError
  | .uriError => .uri

theorem of_fault (f : Fault) : (fault f).error = .native f := by cases f <;> rfl

theorem fault_iff (k : Kind) : (∃ f, k.error = .native f) ↔ k ≠ .eval := by
  cases k <;> simp [error]

theorem distinct (a b : Kind) :
    (a.intrinsic = b.intrinsic ↔ a = b) ∧ (a.prototype = b.prototype ↔ a = b) := by
  cases a <;> cases b <;> decide

theorem installed (k : Kind) : k.error ∈ errorKinds := by cases k <;> decide

theorem constructor (k : Kind) (r : Realm) :
    k.intrinsic.get r = r.errorConstructor k.error := by cases k <;> rfl

theorem proto (k : Kind) (r : Realm) :
    k.prototype.get r = r.errorProto k.error := by cases k <;> rfl

theorem binding (k : Kind) (r : Realm) :
    k.intrinsic.binding r = (k.error.name,r.errorConstructor k.error) := by cases k <;> rfl

theorem attributes (k : Kind) (r : Realm) :
    k.intrinsic.globalName = some k.error.name ∧ constructorLength k.intrinsic = 1 ∧
    k.error.arity = 1 ∧ constructorParent r k.intrinsic = Intrinsic.Error.get r := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem exposed (k : Kind) (access : SharedAccess) : k.intrinsic ∈ access.bindings := by
  unfold SharedAccess.bindings
  split <;> cases k <;> decide

theorem global (k : Kind) (r : Realm) (access : SharedAccess) :
    (k.error.name,k.intrinsic.get r) ∈ globalConstructors r access := by
  exact List.mem_map.mpr ⟨k.intrinsic,k.exposed access,by rw [k.binding,k.constructor]⟩

theorem property (k : Kind) {r : Realm} {h : Heap} {thisValue : ObjectId} {opts : Options}
    (globals : globalProperties r h thisValue opts) :
    own h r.globalObject (.str k.error.name) =
      some (Attributes.data {} (.object (k.intrinsic.get r))) := by
  have found := globals.2.2.2.2.2.2.1 k.intrinsic
    (List.mem_append_left _ (List.mem_append_right _ (k.exposed opts.shared)))
  rw [k.binding] at found
  exact found

/-- These equivalences use the actual named addresses of the realm
layout. No distinctness hypothesis on errors is needed. -/
theorem identities (p : Policies) (base : Nat) (a b : Kind) :
    let r := realm p base
    (a.intrinsic.get r = b.intrinsic.get r ↔ a = b) ∧
    (r.errorProto a.error = r.errorProto b.error ↔ a = b) ∧
    a.intrinsic.get r ≠ r.errorProto b.error := by
  intro r
  rw [←a.proto,←b.proto]
  refine ⟨⟨fun eq => (distinct a b).1.mp (intrinsic_injective _ _ _ _ eq),by rintro rfl; rfl⟩,
    ⟨?_,by rintro rfl; rfl⟩,?_⟩
  · intro eq
    exact (distinct a b).2.mp (Slot.extra.inj (slot_injective p base
      (a := .extra a.prototype) (b := .extra b.prototype) eq))
  · intro eq
    cases slot_injective p base (a := .intrinsic a.intrinsic) (b := .extra b.prototype) eq

theorem disjoint (p q : Policies) {base other : Nat} (apart : base + 129 ≤ other) (a b : Kind) :
    a.intrinsic.get (realm p base) ≠ b.intrinsic.get (realm q other) ∧
    (realm p base).errorProto a.error ≠ (realm q other).errorProto b.error := by
  rw [←a.proto,←b.proto]
  exact ⟨separate p q apart (.intrinsic a.intrinsic) (.intrinsic b.intrinsic),
    separate p q apart (.extra a.prototype) (.extra b.prototype)⟩

end Kind

end Ecma262.Runtime.NativeErrors

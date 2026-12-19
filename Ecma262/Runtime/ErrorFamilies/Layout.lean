module

public import Ecma262.Runtime.NativeErrors
public import Ecma262.Runtime.RealmAudit

@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open RealmLayout RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def intrinsic : ErrorKind → Intrinsic
  | .base => .Error
  | .eval => .EvalError
  | .native f => (NativeErrors.Kind.fault f).intrinsic
  | .aggregate => .AggregateError
  | .suppressed => .SuppressedError

def prototype : ErrorKind → Extra
  | .base => .errorProto
  | .eval => .evalErrorProto
  | .native f => (NativeErrors.Kind.fault f).prototype
  | .aggregate => .aggregateErrorProto
  | .suppressed => .suppressedErrorProto

def ctorParent (r : Realm) (k : ErrorKind) :=
  if k = .base then r.functionProto else r.errorConstructor .base

def protoParent (r : Realm) (k : ErrorKind) :=
  if k = .base then r.objectProto else r.errorProto .base

theorem listed (k : ErrorKind) : k ∈ errorKinds := by
  cases k <;> try decide
  rename_i f
  rw [←NativeErrors.Kind.of_fault f]
  exact NativeErrors.Kind.installed _

theorem ids (r : Realm) (k : ErrorKind) :
    (intrinsic k).get r = r.errorConstructor k ∧
    (prototype k).get r = r.errorProto k ∧
    (intrinsic k).binding r = (k.name,r.errorConstructor k) ∧
    (intrinsic k).globalName = some k.name ∧
    constructorLength (intrinsic k) = k.arity ∧
    constructorParent r (intrinsic k) = ctorParent r k := by
  cases k <;> try exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rename_i f
  cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem separate (p : Policies) (base : Nat) (k l : ErrorKind) :
    let r := realm p base
    (r.errorConstructor k = r.errorConstructor l ↔ k = l) ∧
    (r.errorProto k = r.errorProto l ↔ k = l) ∧
    r.errorConstructor k ≠ r.errorProto l := by
  intro r
  rw [←(ids r k).1,←(ids r l).1,←(ids r k).2.1,←(ids r l).2.1]
  have tag : (intrinsic k = intrinsic l ↔ k = l) ∧ (prototype k = prototype l ↔ k = l) := by
    rcases k with _|_|f|_|_ <;> rcases l with _|_|g|_|_ <;> try cases f
    all_goals try cases g
    all_goals decide
  refine ⟨⟨fun eq => tag.1.mp (intrinsic_injective _ _ _ _ eq),by rintro rfl; rfl⟩,
    ⟨?_,by rintro rfl; rfl⟩,?_⟩
  · intro eq
    exact tag.2.mp (Slot.extra.inj (slot_injective p base
      (a := .extra (prototype k)) (b := .extra (prototype l)) eq))
  · intro eq
    cases slot_injective p base (a := .intrinsic (intrinsic k))
      (b := .extra (prototype l)) eq

theorem exposed (k : ErrorKind) (access : SharedAccess) : intrinsic k ∈ access.bindings := by
  cases k
  case native f => exact (NativeErrors.Kind.fault f).exposed access
  case eval => exact NativeErrors.Kind.eval.exposed access
  all_goals unfold SharedAccess.bindings; split <;> decide

/-- The global initialization and CreateIntrinsics snapshots are distinct.
Check the identity of the global value against the intrinsic and relate
its constructor metadata and both prototype links to that same identity. -/
structure Resolved (r : Realm) (h g : Heap) (k : ErrorKind) : Prop where
  identity : (intrinsic k).get r = r.errorConstructor k
  protoId : (prototype k).get r = r.errorProto k
  global : own g r.globalObject (.str k.name) =
    some (Attributes.data {} (.object (r.errorConstructor k)))
  function : FunctionAt r h (r.errorConstructor k) ⟨k.name,none⟩ k.arity
    (ctorParent r k) true false
  forward : pointsTo h (r.errorConstructor k) (key "prototype") (r.errorProto k)
  back : pointsTo h (r.errorProto k) (key "constructor") (r.errorConstructor k)

variable {r : Realm} {h g before : Heap} {opts : Options}

theorem resolve {thisValue : ObjectId} (post : InitialState r before h g thisValue opts)
    (k : ErrorKind) : Resolved r h g k := by
  obtain ⟨ctor,proto,binding,_,len,parent⟩ := ids r k
  have found := post.globalBindings.2.2.2.2.2.2.1 (intrinsic k)
    (List.mem_append_left _ (List.mem_append_right _ (exposed k opts.shared)))
  rw [binding,ctor] at found
  have fn := post.functions.1 (intrinsic k) (List.mem_append_left _ (exposed k .concurrent))
  rw [binding,len,parent,ctor] at fn
  have pair : (r.errorConstructor k,r.errorProto k) ∈ prototypePairs r := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k,listed k,rfl⟩)
  obtain ⟨forward,back⟩ := post.prototypes.2.1 _ pair
  refine ⟨ctor,proto,found,fn,forward,back ?_ (.inl ?_)⟩
  · intro eq
    have impossible := post.intrinsicIds.1 (intrinsic k) .Iterator (ctor.trans eq)
    rcases k with _|_|f|_|_ <;> try cases f
    all_goals contradiction
  · intro eq
    have impossible := post.intrinsicIds.1 (intrinsic k) .WeakRef (ctor.trans eq)
    rcases k with _|_|f|_|_ <;> try cases f
    all_goals contradiction

theorem from_report (empty : ∀ o, before.objects o = none)
    (injective : ∀ i j, Intrinsic.get r i = Intrinsic.get r j → i = j)
    (report : RealmAudit.report r h g opts = RealmAudit.expected r opts) :
    ∀ k, Resolved r h g k := resolve (RealmAudit.report_sound empty injective report)

end Ecma262.Runtime.ErrorFamilies

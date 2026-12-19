module

public import Ecma262.Runtime.NativeErrors.Family

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.NativeErrors
open RealmLayout RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

variable {r : Realm} {h : Heap} {k : Kind}

/-- The actual cells written by the installer, at the intrinsic
addresses. These are distinct from the objects allocated by a call. -/
structure Installed (r : Realm) (h : Heap) (k : Kind) : Prop where
  ctor : h.objects (k.intrinsic.get r) = some (linkedCtor r k.error)
  proto : h.objects (k.prototype.get r) = some (linkedProto r k.error)

private theorem unaffected (p : Policies) (base : Nat) (h : Heap) (i : Nat) (high : base + 129 ≤ i)
    (s : Slot) (ctor : s ≠ .intrinsic .Error) (proto : s ≠ .extra .errorProto) :
    let r := realm p base
    (throughErrors r h i).objects (s.get r) = (preparedErrors r h).objects (s.get r) := by
  intro r
  have c : s.get r ≠ r.errorConstructor .base :=
    fun same => ctor (slot_injective p base (b := .intrinsic .Error) same)
  have b : s.get r ≠ r.errorProto .base :=
    fun same => proto (slot_injective p base (b := .extra .errorProto) same)
  have low := Nat.lt_of_lt_of_le (assigned p base s).2 high
  unfold throughErrors withMethods withStatic
  rw [methods_outside _ _ _ _ _ _ _ b (.inl (Nat.lt_succ_of_lt low)),
      methods_outside _ _ _ _ _ _ _ c (.inl low)]

/-- Adding Error.isError and Error.prototype.toString leaves all
twelve NativeError objects exactly as linked by installErrors. -/
theorem installed (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (k : Kind) :
    let r := realm p base
    Installed r (throughErrors r h i) k := by
  intro r
  obtain ⟨ctor,proto⟩ := prepared_links p base h k.error k.installed
  rw [←k.constructor] at ctor
  rw [←k.proto] at proto
  exact ⟨(unaffected p base h i high (.intrinsic k.intrinsic)
    (by cases k <;> decide) (by intro e; cases e)).trans ctor,
    (unaffected p base h i high (.extra k.prototype)
      (by intro e; cases e) (by cases k <;> decide)).trans proto⟩

theorem initialized (p : Policies) (base : Nat) (h h₁ : Heap) (i : Nat)
    (opening : Runs (stageDispatch (realm p base)) h (registerKeys (realm p base)) h₁ (.ok ()))
    (empty : ∀ o : ObjectId, base < o.id → o.id < base + 129 → h₁.objects o = none)
    (high : base + 129 ≤ i) (space : Unused h₁ i 2) :
    let r := realm p base
    Runs (stageDispatch r) h (stage r) (throughErrors r h₁ i) (.ok ()) ∧
      ∀ k, Installed r (throughErrors r h₁ i) k :=
  ⟨stage_success p base h h₁ i opening empty high space,installed p base h₁ i high⟩

theorem Installed.functionAt (live : Installed r h k)
    (notThrower : k.intrinsic.get r ≠ r.throwTypeError) :
    FunctionAt r h (k.intrinsic.get r) ⟨k.error.name,none⟩ 1
      (Intrinsic.Error.get r) true false := by
  refine ⟨_,live.ctor,?_⟩
  unfold BuiltinFunctionObject
  rw [decide_eq_true notThrower]
  refine ⟨.errorCtor k.error,k.error.name,k.error.name,rfl,rfl,rfl,⟨rfl,.inl rfl⟩,
    ?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,by intro;contradiction⟩
  all_goals cases k <;> rfl

theorem functionAt (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (k : Kind) :
    let r := realm p base
    FunctionAt r (throughErrors r h i) (k.intrinsic.get r) ⟨k.error.name,none⟩ 1
      (Intrinsic.Error.get r) true false := by
  apply (installed p base h i high k).functionAt
  intro same
  have eq := intrinsic_injective p base k.intrinsic .ThrowTypeError same
  cases k <;> contradiction

/-- Constructor and prototype properties, including all attribute
bits. The prototype itself lacks [[ErrorData]]. -/
theorem Installed.properties (live : Installed r h k) :
    let ctor := k.intrinsic.get r
    let proto := k.prototype.get r
    own h ctor (key "prototype") = some (constant.data (.object proto)) ∧
      own h proto (key "constructor") = some (Attributes.data {} (.object ctor)) ∧
      own h proto (key "message") = some (Attributes.data {} (.string JSString.empty)) ∧
      own h proto (key "name") = some (Attributes.data {} (.string k.error.name)) ∧
      ∃ c, h.objects proto = some c ∧ c.flavor = .ordinary ∧
        c.base.prototype = some (r.errorProto .base) ∧ c.errorData = false := by
  dsimp only
  refine ⟨?_,?_,?_,?_,_,live.proto,rfl,?_,rfl⟩
  all_goals try simp only [own,live.ctor,live.proto,Option.bind_some]
  all_goals cases k <;> rfl

end Ecma262.Runtime.NativeErrors

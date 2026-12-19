module

public import Ecma262.Runtime.TypedIndex.Allocation

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h start mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
  {op : Operation} {num : Numeric}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem type_error (ins : Abstract r h)
    (wrong : ∀ f, validate dispatch recv (enter h r f) (enter h r f) (.error (.fault .typeError)))
    (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r (label op) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  obtain ⟨f,prop,entry⟩ := ins.methods _ (listed op)
  have link : Link r h (label op) (arity op) (.typedMethod (code op)) f := ⟨prop,entry⟩
  apply (public_iff ins link).mpr
  exact ⟨_,(enter h r f).set err (errorCell (r.errorProto (.native .typeError))),.fault .typeError,
    .inr ⟨_,wrong f,rfl⟩,⟨err,fresh,rfl,rfl⟩,rfl⟩

theorem prototype_rejected (ins : Abstract r h) (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r (label op) (.object r.typedArrayProto) args)
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  obtain ⟨c,seen,_,plain,_⟩ := ins.ordinary
  apply type_error ins _ fresh
  intro f
  have bad : slots r.typedArrayProto (enter h r f) (enter h r f) (.error (.fault .typeError)) :=
    .inl ⟨_,c,⟨c,seen,rfl,rfl⟩,by simp only [plain]; exact ⟨rfl,rfl⟩⟩
  exact .inr ⟨_,.inr ⟨_,bad,rfl⟩,rfl⟩

theorem invalid_receiver (ins : Abstract r h) (found : h.objects o = some c)
    (typed : c.typedArray = some view) (seen : h.objects view.buffer = some backing)
    (slot : backing.buffer = some b) (plain : b.growable = false)
    (invalid : (TypedWitness.mk o view (if b.detached then none else some b.byteLength)).outOfBounds = true)
    (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r (label op) (.object o) args)
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  apply type_error ins _ fresh
  intro f
  apply (fixed_validate (h := enter h r f) found typed seen slot plain).mpr
  exact ⟨rfl,(ite_eq_left invalid).symm⟩

/-- When the last conversion invalidates the chosen index, the length
captured during initial validation cannot rescue the write. -/
theorem invalid_after (conversion : convert δ r w.view.element value h mid (.ok num))
    (idx : z = .finite i) (invalid : Absent mid w.obj i) (safe : i < 2^53) :
    replace δ r w value z h mid (.error (.fault .rangeError)) := by
  subst z
  exact .inl ⟨_,_,conversion,.inl ⟨_,false,(invalid.invalid safe).mpr ⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem conversion_first (big : w.view.element.big = true) :
    replace δ r w .undefined z = failure .typeError := by
  have bad : convert δ r w.view.element .undefined = failure .typeError := by
    rw [convert,ite_eq_left big]
    change followed (failure .typeError : Effect Int) _ = _
    exact followed_failure ..
  rw [replace,bad,followed_failure]

/-- A missing source position copied to a BigInt view produces TypeError
even when a different, chosen position passed revalidation. -/
theorem missing_bigint (absent : Absent h o i) (safe : i < 2^53) (other : z ≠ .finite i)
    (found : h.objects target = some c) (typed : c.typedArray = some view)
    (big : view.element.big = true) :
    write δ r o target z num i h h (.error (.fault .typeError)) := by
  rw [write,source,ite_eq_right other]
  refine .inl ⟨_,_,(absent.get safe).mpr ⟨rfl,rfl⟩,
    .inl ⟨_,_,(slots_at found typed).mpr ⟨rfl,rfl⟩,.inr ⟨_,?_,rfl⟩⟩⟩
  simp only [convert,big,ite_true]
  exact .inr ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem missing_number (small : view.element.big = false) :
    convert δ r view.element .undefined = success (.number .nan) := by
  rw [convert,ite_eq_right (by simp [small])]
  change followed (success Number.nan) _ = _
  exact followed_success ..

theorem invalidated_at (atIndex : ArrayFn.inRange w.length z = some i)
    (safe : i < 2^53) (absent : Absent h w.obj i) :
    pick δ w z h final out ↔ final = h ∧ out = .ok .undefined := by
  simp only [pick,atIndex,absent.get safe]

/-- Prefix positions of a live length-tracking view may still be present.
No access or comparison with undefined is made on its absent tail. -/
theorem invalidated_index (snap : validate dispatch recv h start (.ok w)) (positive : w.length ≠ 0)
    (coerced : ArraySearch.normalize dispatch r arg w.length start mid (.ok z))
    (safe : w.length < 2^53)
    (absent : ∀ i, z.clamp w.length ≤ i → i < w.length → Absent mid w.obj i) :
    Runs dispatch h (TypedFn.indexOf r recv search arg) mid (.ok ArrayFn.missingIndex) := by
  change run dispatch _ _ _ _
  rw [indexOf]
  refine .inl ⟨_,_,snap,?_⟩
  simp only [forward,ite_eq_right positive]
  refine .inl ⟨_,_,coerced,(strict_skips ?_).mpr ⟨rfl,rfl⟩⟩
  intro i mem
  obtain ⟨lo,hi⟩ := (ArraySearch.forward_member _).mp mem
  exact ⟨absent i lo hi,Nat.lt_trans hi safe⟩

theorem invalidated_last (snap : validate dispatch recv h start (.ok w)) (positive : w.length ≠ 0)
    (coerced : ArraySearch.normalize dispatch r arg w.length start mid (.ok z))
    (safe : w.length < 2^53)
    (absent : ∀ i, i < ArrayFn.reverseCount w.length z → Absent mid w.obj i) :
    Runs dispatch h (TypedFn.lastIndexOf r recv search (some arg)) mid (.ok ArrayFn.missingIndex) := by
  change run dispatch _ _ _ _
  rw [lastIndexOf]
  refine .inl ⟨_,_,snap,?_⟩
  simp only [backward,ite_eq_right positive]
  refine .inl ⟨_,_,coerced,(strict_skips ?_).mpr ⟨rfl,rfl⟩⟩
  intro i mem
  exact ⟨absent i (ArraySearch.backward_member.mp mem),
    (ArraySearch.backward_safe safe (ArraySearch.backward_bound _ _) mem).1⟩

theorem invalidated_includes (snap : validate dispatch recv h start (.ok w))
    (coerced : ArraySearch.normalize dispatch r arg w.length start mid (.ok z))
    (safe : w.length < 2^53) (visits : z.clamp w.length < w.length)
    (absent : Absent mid w.obj (z.clamp w.length)) :
    Runs dispatch h (TypedFn.includes r recv .undefined arg) mid (.ok (.boolean true)) := by
  change run dispatch _ _ _ _
  rw [includes]
  refine .inl ⟨_,_,snap,?_⟩
  simp only [forward,ite_eq_right (by omega : w.length ≠ 0)]
  refine .inl ⟨_,_,coerced,?_⟩
  simp only [ascending]
  rw [show w.length - z.clamp w.length =
    (w.length - z.clamp w.length - 1) + 1 by omega,List.range'_succ]
  exact (includes_undefined absent (Nat.lt_trans visits safe)).mpr ⟨rfl,rfl⟩

end Ecma262.Runtime.TypedIndex

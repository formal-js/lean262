module

public import Ecma262.Runtime.TypedIndex.Validation
public import Ecma262.Runtime.ViewConstructorsDirect
public import Ecma262.Runtime.BufferConstructors.Slots

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {x : Number} {e : Buffer.Element} {order : Memory.Order}

open CollectionKeys.Methods (read_at)
open BufferConstructors (read_slots)

theorem slots_at (found : h.objects o = some c) (typed : c.typedArray = some view) :
    slots o h final out ↔ final = h ∧ out = .ok view := by
  constructor
  · rintro (⟨_,_,⟨_,seen,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · rw [found] at seen
      cases seen; cases eq
      simp only [typed] at go
      exact go
    · contradiction
  · rintro ⟨rfl,rfl⟩
    exact .inl ⟨_,c,⟨_,found,rfl,rfl⟩,by simp only [typed]; exact ⟨rfl,rfl⟩⟩

theorem valid_detached (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (off : b.detached = true) : valid δ o x h h (.ok false) := by
  refine .inl ⟨h,view,(slots_at found typed).mpr ⟨rfl,rfl⟩,
    .inl ⟨h,b,ViewConstructors.hasSlots seen slot,?_⟩⟩
  simp only [off,ite_true]
  exact ⟨rfl,rfl⟩

theorem get_detached (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (off : b.detached = true) : getElement δ o x h h (.ok .undefined) :=
  .inl ⟨h,false,valid_detached found typed seen slot off,rfl,rfl⟩

theorem fixed_witness (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) :
    witness δ o order h final out ↔
      final = h ∧ out = .ok ⟨o,view,if b.detached then none else some b.byteLength⟩ := by
  rw [← run_witness]
  simp only [run,makeTypedArrayWithBufferWitnessRecord,typedArraySlots,Bind.bind,
    Program.bind_assoc,read_at found,typed]
  change Runs δ h (Program.bind (bufferSlots view.buffer) _) final out ↔ _
  rw [read_slots seen slot]
  cases off : b.detached
  · simp only [Bool.false_eq_true,ite_false,arrayBufferByteLength,Bind.bind,Program.bind_assoc,
      read_slots seen slot,plain,off]
    exact EnvironmentRecords.finish_iff
  · exact EnvironmentRecords.finish_iff

theorem fixed_validate (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) :
    let w : TypedWitness := ⟨o,view,if b.detached then none else some b.byteLength⟩
    validate δ (.object o) h final out ↔
      final = h ∧ out = (if w.outOfBounds then .error (.fault .typeError) else .ok w) := by
  intro w
  simp [validate,bounds,followed,fixed_witness found typed seen slot plain]
  change (∃ y x, (y = h ∧ x = w) ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,go⟩; split at go <;> simp_all [ReferenceRecords.failure,success]
  · rintro ⟨rfl,rfl⟩; exact ⟨_,_,⟨rfl,rfl⟩,by split <;> exact ⟨rfl,rfl⟩⟩

theorem fixed_valid (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) :
    let w : TypedWitness := ⟨o,view,if b.detached then none else some b.byteLength⟩
    valid δ o x h final out ↔
      final = h ∧ out = .ok (!w.outOfBounds && (typedIndex x).any (· < w.length)) := by
  intro w
  rw [← run_valid]
  simp only [run,isValidIntegerIndex,typedArraySlots,Bind.bind,Program.bind_assoc,
    read_at found,typed]
  change Runs δ h (Program.bind (bufferSlots view.buffer) _) final out ↔ _
  rw [read_slots seen slot]
  unfold w
  cases off : b.detached
  · simp only [Bool.false_eq_true,ite_false]
    cases typedIndex x
    · simp only [Option.any_none,Bool.and_false]
      exact EnvironmentRecords.finish_iff
    · rw [Conventions.question_iff]
      have known := fun m res => (fixed_witness (order := .unordered) (δ := δ)
        (final := m) (out := res) found typed seen slot plain)
      simp only [← run_witness,run,off,Bool.false_eq_true,ite_false] at known
      simp [known]
      constructor
      · rintro ⟨_,_,⟨rfl,rfl⟩,go⟩; exact EnvironmentRecords.finish_iff.mp go
      · rintro ⟨rfl,rfl⟩; exact ⟨_,_,⟨rfl,rfl⟩,.done⟩
  · exact EnvironmentRecords.finish_iff

end Ecma262.Runtime.TypedIndex

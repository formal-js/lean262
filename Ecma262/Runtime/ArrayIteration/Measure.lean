module

public import Ecma262.Runtime.ArrayIteration.Products
public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.Runtime.ViewConstructorsWitness

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open CollectionKeys.Methods (read_at)
open BufferConstructors (read_slots)
open ContainerIterators.Array (measure)
open Memory Sharing

variable {view : TypedArraySlots} {backing : Cell} {b : BufferSlots}
  {msg : Payload} {block : Nat}

def checked (w : TypedWitness) : Effect Nat :=
  if w.outOfBounds then failure .typeError else success w.length

def sample (δ : Dispatch) (r : Realm) (o : ObjectId) (c : Cell) : Effect Nat :=
  if c.typedArray.isSome then
    followed (run δ (makeTypedArrayWithBufferWitnessRecord o .sc)) checked
  else RegExpReplaceAudit.readLength δ r o lengthKey

theorem measured :
    run δ (measure r o source) = sample δ r o source := by
  unfold ContainerIterators.Array.measure sample
  split
  · simp only [validateTypedArrayBounds,Bind.bind,run_bind,OperatorsAudit.followed_assoc]
    apply congrArg (followed _)
    funext w
    unfold checked
    split
    · rw [run_raise,followed_failure]
    · simp only [pure,run_done,followed_success]
  · exact RegExpReplaceAudit.run_length

theorem generic (untyped : source.typedArray = none) :
    sample δ r o source = RegExpReplaceAudit.readLength δ r o lengthKey := by
  simp [sample,untyped]

theorem generic_bound (untyped : source.typedArray = none)
    (go : sample δ r o source h final (.ok len)) : len < 2^53 := by
  rw [generic untyped] at go
  exact RegExpReplaceAudit.length_bound go

theorem typed (found : h.objects o = some source) (kind : source.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b) :
    sample δ r o source h final out ↔
      if b.detached then final = h ∧ out = .error (.fault .typeError)
      else followed (run δ (arrayBufferByteLength view.buffer .sc))
        (fun n => checked ⟨o,view,some n⟩) h final out := by
  have witness :
      ∀ m result, run δ (makeTypedArrayWithBufferWitnessRecord o .sc) h m result ↔
        (if b.detached then success (⟨o,view,none⟩ : TypedWitness)
        else followed (run δ (arrayBufferByteLength view.buffer .sc))
          (fun n => success (⟨o,view,some n⟩ : TypedWitness))) h m result := by
    intro m result
    simp only [run,makeTypedArrayWithBufferWitnessRecord,typedArraySlots,Bind.bind,
      Program.bind_assoc,read_at found,kind]
    change Runs δ h (Program.bind (bufferSlots view.buffer) _) m result ↔ _
    rw [read_slots seen slot]
    have doneEq (v : TypedWitness) (z : Heap) : Runs δ z (.done v) m result ↔ m = z ∧ result = .ok v := ArrayInstances.done_iff
    cases off : b.detached
    · simp only [Bool.false_eq_true,ite_false,pure,Conventions.question_iff,followed,
        doneEq,success,run]
    · exact EnvironmentRecords.finish_iff
  simp only [sample,kind,Option.isSome_some,ite_true,followed,witness]
  split
  · simp [success]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,ok⟩; exact ok
    · exact fun ok => ⟨_,_,⟨rfl,rfl⟩,ok⟩
  · simp [followed,success]; grind

theorem fixed (found : h.objects o = some source) (kind : source.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) :
    sample δ r o source h final out ↔
      checked ⟨o,view,if b.detached then none else some b.byteLength⟩ h final out := by
  rw [typed found kind seen slot]
  cases off : b.detached with
  | true => rfl
  | false =>
    have step : TemplateAudit.Exact δ h (arrayBufferByteLength view.buffer .sc) h b.byteLength := by
      intro m result
      simp only [arrayBufferByteLength,Bind.bind,read_slots seen slot,plain,off,
        Bool.false_eq_true,ite_false]
      exact EnvironmentRecords.finish_iff
    unfold TemplateAudit.Exact at step
    simp [followed,run,step]
    grind

/-- The local operational model records a fresh sequentially consistent
length read, including when that read makes the view out of bounds. The
memory model then constrains those bytes in a candidate execution. -/
theorem shared (found : h.objects o = some source) (kind : source.typedArray = some view)
    (available : msg.Available h view.buffer) (grow : msg.lengthBlock = some block) :
    sample δ r o source h final out ↔
      ∃ bytes : Bytes, bytes.length = 8 ∧
        let capacity := Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bytes)
        let observed := DataBlocks.emit h [lengthRead block .sc bytes]
        checked ⟨o,view,some capacity⟩ observed final out := by
  obtain ⟨_,seen,slot⟩ := available.2
  rw [typed found kind seen slot]
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,followed,run,
    Payload.growable available grow]
  constructor
  · rintro (⟨_,_,⟨bs,len,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      exact ⟨bs,len,go⟩
    · contradiction
  · rintro ⟨bs,len,go⟩
    exact .inl ⟨_,_,⟨bs,len,rfl,rfl⟩,go⟩

theorem checked_bound (cap : n < 2^53)
    (go : checked ⟨o,view,some n⟩ h final (.ok len)) : len < 2^53 := by
  unfold checked at go
  split at go
  · cases go.2
  rename_i valid
  have eq := Except.ok.inj go.2
  simp only [TypedWitness.outOfBounds,TypedWitness.length] at valid eq
  cases a : view.arrayLength <;> simp [a] at valid eq
  · rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  · rename_i size
    obtain ⟨_,span⟩ := valid
    have : 0 < view.element.size := by
      cases view.element <;> first | decide | skip
      rename_i format
      cases format <;> decide
    subst len
    have := Nat.le_mul_of_pos_right size this
    omega

end Ecma262.Runtime.ArrayIteration

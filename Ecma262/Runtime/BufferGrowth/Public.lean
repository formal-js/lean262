module

public import Ecma262.Runtime.BufferGrowth.Retry

@[expose] public section

namespace Ecma262.Runtime.BufferGrowth
open ReferenceRecords
open WeakConstructors (enter)
open BufferPublic (Link publicCall receiver)
open BufferConstructors (Record)
open Sharing Sharing.Grow
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h startHeap mid base final : Heap} {δ : Dispatch} {args : List Value}
  {o fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {access : SharedAccess}
  {c : Cell} {i len n cap size k : Nat} {b : BufferSlots} {msg : Payload} {req : Request}
local notation "dispatch" => ecmaDispatch initial opts host policy

open BigIntAudit.Width (index index_steps)
open CollectionAbrupt (Published)
variable {e : Abrupt}

theorem listed : (lit "grow",some 1,ArrayBufferMethod.grow) ∈ arrayBufferProperties true := by
  decide +kernel

def standard (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Value :=
  fun h final out => ∃ i cap, Live o h i cap ∧ retry δ ⟨i,n,cap,δ.host.agent.littleEndian⟩ h final out

def choice (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Value :=
  followed (hook δ o n) fun handled =>
    if handled then success .undefined else standard δ o n

noncomputable def argumentStep (δ : Dispatch) (r : Realm) (arg : Value)
    (input : ObjectId × BufferSlots) : Effect Value :=
  match input.2.maxByteLength with
  | none => failure .typeError
  | some _ => followed (index δ r arg) (choice δ input.1)

/-- RequireInternalSlot and IsSharedArrayBuffer are both pure. Only
after both succeed can ToIndex, and then the host action, run. -/
noncomputable def effect (δ : Dispatch) (r : Realm) (recv arg : Value) : Effect Value :=
  followed (receiver recv true) (argumentStep δ r arg)

theorem run_standard : run δ (fallback o n) = standard δ o n := by
  funext h final out
  simp only [run,live_iff,standard,retry_iff]

theorem run_choice : run δ (afterIndex o n) = choice δ o n := by
  simp only [afterIndex,choice,Bind.bind,run_bind,run_hook]
  congr 1; funext handled; split
  · exact run_done _
  · exact run_standard

theorem algorithm :
    run δ (arrayBufferMethod r .grow recv args) = effect δ r recv (argument args 0) := by
  change run δ (growSharedArrayBuffer r recv _) = _
  rw [factor,run_bind,BufferPublic.run_receiver,effect]
  congr 1
  funext pair; obtain ⟨obj,slots⟩ := pair
  simp only [argumentStep,afterReceiver]
  cases slots.maxByteLength
  · exact run_raise _
  · simp only [Bind.bind,run_bind,index_steps,run_choice]

theorem public_methods (ins : Record r h true access) :
    ∃ fn, Link r h true (lit "grow") 1 .grow fn ∧
      ∀ final out, Runs dispatch h (publicCall r true (lit "grow") recv args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r recv (argument args 0)) h final out :=
  BufferPublic.all_methods ins listed algorithm

theorem public_iff (ins : Record r h true access)
    (link : Link r h true (lit "grow") 1 .grow fn) :
    Runs dispatch h (publicCall r true (lit "grow") recv args) final out ↔
      ArrayPublic.observe r fn (effect dispatch r recv (argument args 0)) h final out := by
  have read := BufferPublic.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get _ _) _) _ _ ↔ _
  rw [ProxyAudit.exact_bind read]
  exact BufferPublic.action link.2 algorithm

theorem receiver_eligible (found : h.objects o = some c) (slot : c.buffer = some b)
    (shared : b.isShared = true) (max : b.maxByteLength = some cap) :
    effect δ r (.object o) arg h final out ↔
    followed (index δ r arg) (choice δ o) h final out := by
  change effect δ r (.object o) (argument [arg] 0) h final out ↔ _
  rw [← algorithm,run]
  change Runs _ _ (growSharedArrayBuffer _ _ _) _ _ ↔ _
  rw [factor,BufferConstructors.receiver found slot shared]
  simp only [afterReceiver,max]
  change run δ (Program.bind (interpret (toIndex r.options arg)) (afterIndex o)) h final out ↔ _
  rw [run_bind,index_steps]
  simp only [run_choice]

theorem fixed (found : h.objects o = some c) (slot : c.buffer = some b)
    (shared : b.isShared = true) (max : b.maxByteLength = none) :
    effect δ r (.object o) arg h final out ↔
    final = h ∧ out = .error (.fault .typeError) := by
  change effect δ r (.object o) (argument [arg] 0) h final out ↔ _
  rw [← algorithm,run]
  change Runs _ _ (growSharedArrayBuffer _ _ _) _ _ ↔ _
  rw [factor,BufferConstructors.receiver found slot shared]
  simp only [afterReceiver,max]
  exact EnvironmentRecords.finish_iff

theorem index_bound (ok : index δ r arg h final (.ok n)) : n < 2^53 := by
  rw [← index_steps] at ok
  exact bounded ok

theorem choice_ok :
    choice δ o n h final (.ok v) ↔ v = .undefined ∧
    ((∃ after, Runs δ h (δ.host.growBuffer o n) after (.ok true) ∧
      update δ.host.agent.littleEndian o n h after final) ∨
     ∃ after, Runs δ h (δ.host.growBuffer o n) after (.ok false) ∧
       standard δ o n after final (.ok .undefined)) := by
  rw [choice,followed_ok]
  constructor
  · rintro ⟨_,(_|_),go,tail⟩
    · have eq : v = .undefined := by
        obtain ⟨_,_,_,reads⟩ := tail
        exact (retry_ok.mp reads).1
      subst v
      exact ⟨rfl,.inr ⟨_,hook_fallback.mp go,tail⟩⟩
    · obtain ⟨rfl,eq⟩ := tail
      exact ⟨Except.ok.inj eq,.inl go⟩
  · rintro ⟨rfl,done|⟨_,go,tail⟩⟩
    · exact ⟨_,true,done,rfl,rfl⟩
    · exact ⟨_,false,hook_fallback.mpr go,tail⟩

theorem choice_error :
    choice δ o n h final (.error e) ↔
    (∃ after, Runs δ h (δ.host.growBuffer o n) after (.error e) ∧ refusal o n h after e final) ∨
    (e = .fault .rangeError ∧ ∃ after, Runs δ h (δ.host.growBuffer o n) after (.ok false) ∧
      standard δ o n after final (.error (.fault .rangeError))) := by
  rw [choice,followed_error]
  constructor
  · rintro (bad|⟨_,(_|_),go,tail⟩)
    · exact .inl bad
    · have eq : e = .fault .rangeError := by
        obtain ⟨_,_,_,reads⟩ := tail
        obtain ⟨_,_,_,_,_,eq,_⟩ := retry_err.mp reads
        exact eq
      subst e
      exact .inr ⟨rfl,_,hook_fallback.mp go,tail⟩
    · cases tail.2
  · rintro (bad|⟨rfl,_,go,tail⟩)
    · exact .inl bad
    · exact .inr ⟨_,false,hook_fallback.mpr go,tail⟩

end Ecma262.Runtime.BufferGrowth

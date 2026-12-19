module

public import Ecma262.Runtime.BufferPublic
public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.BufferAudit
open StandardObjects ReferenceRecords BufferConstructors WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h z : Heap} {δ : Dispatch} {args : List Value}
    {o fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {recv v : Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {shared : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

inductive Field where
  | bytes (shared : Bool)
  | maximum (shared : Bool)
  | detached | resizable | growable

namespace Field
def sharedFlag : Field → Bool
  | .bytes s | .maximum s => s
  | .growable => true
  | _ => false

def label : Field → JSString
  | .bytes _ => lit "byteLength"
  | .maximum _ => lit "maxByteLength"
  | .detached => lit "detached"
  | .resizable => lit "resizable"
  | .growable => lit "growable"

def op : Field → ArrayBufferMethod
  | .bytes s => .byteLength s
  | .maximum s => .maxByteLength s
  | .detached => .detached
  | .resizable => .resizable
  | .growable => .growable

theorem listed (k : Field) :
    (k.label,none,k.op) ∈ arrayBufferProperties k.sharedFlag := by
  cases k <;> first | decide +kernel | rename_i s; cases s <;> decide +kernel

def read (δ : Dispatch) (o : ObjectId) (b : BufferSlots) : Field → Effect Value
  | .bytes s =>
    if b.detached then success (.number .zero)
    else if s then followed (run δ (arrayBufferByteLength o .sc)) fun n =>
      success (.number (Number.ofInt n))
    else success (.number (Number.ofInt b.byteLength))
  | .maximum _ =>
    success (.number (Number.ofInt ((if b.detached then 0 else b.maxByteLength.getD b.byteLength) : Nat)))
  | .detached => success (.boolean b.detached)
  | .resizable | .growable => success (.boolean (!b.fixed))

def query (δ : Dispatch) (recv : Value) (k : Field) : Effect Value :=
  followed (BufferPublic.receiver recv k.sharedFlag) fun pair => read δ pair.1 pair.2 k

theorem run_query (k : Field) :
    run δ (arrayBufferMethod r k.op recv args) = query δ recv k := by
  cases k <;> simp only [op,arrayBufferMethod,query,sharedFlag,Bind.bind,run_bind,
    BufferPublic.run_receiver]
  all_goals apply congrArg (followed _); funext ⟨obj,slots⟩
  all_goals try rfl
  all_goals simp only [read,maxByteLengthValue,pure,run_done]
  split
  · exact run_done _
  split <;> simp only [run_bind,run_done,followed_success]

variable {k : Field}
theorem receiver_at (found : h.objects o = some c) :
    query δ (.object o) k h z out ↔
      (match c.buffer with
       | some b => if b.isShared == k.sharedFlag then read δ o b k else failure .typeError
       | none => failure .typeError) h z out := by
  simp only [query,BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,
    OperatorsAudit.followed_assoc]
  rw [followed]
  constructor
  · rintro (⟨_,_,⟨_,see,rfl,eq⟩,tail⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases see.symm.trans found
    cases val : c.buffer with
    | none => simp only [val,followed_failure] at tail; exact tail
    | some b =>
      cases a : b.isShared == k.sharedFlag <;> simp [val,a,followed_failure,followed_success] at tail ⊢ <;> exact tail
  · intro go
    refine .inl ⟨_,_,⟨_,found,rfl,rfl⟩,?_⟩
    cases val : c.buffer with
    | none => simp only [val,followed_failure] at go ⊢; exact go
    | some b =>
      cases a : b.isShared == k.sharedFlag <;> simp [val,a,followed_failure,followed_success] at go ⊢ <;> exact go

theorem accepts (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = k.sharedFlag) :
    query δ (.object o) k h z out ↔ read δ o b k h z out := by
  rw [receiver_at found,slot]
  simp [kind]

def Rejected (h : Heap) (recv : Value) (k : Field) : Prop :=
  match recv with
  | .object o => ∃ c, h.objects o = some c ∧ ∀ b, c.buffer = some b → b.isShared ≠ k.sharedFlag
  | _ => True

theorem rejects (bad : Rejected h recv k) :
    query δ recv k h z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  cases recv with
  | object o =>
    obtain ⟨c,found,no⟩ := bad
    rw [receiver_at found]
    cases slot : c.buffer with
    | none => rfl
    | some b => simp [no _ slot,ReferenceRecords.failure]
  | _ => simp only [query,BufferPublic.receiver,ArgumentAudit.expectObject,followed_failure,
      ReferenceRecords.failure]

end Field
end Ecma262.Runtime.BufferAudit

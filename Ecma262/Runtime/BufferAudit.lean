module

public import Ecma262.Runtime.BufferAudit.Access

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

namespace Field
open Memory Sharing
open TemplateAudit (Exact)
variable {msg : Payload} {block : Nat}

theorem public_sample (ins : Record r h true access)
    (ok : msg.Available h o) (blockId : msg.lengthBlock = some block) :
    Runs dispatch h (fetch r (.object o) (.bytes true)) z out ↔
      ∃ bs : Bytes, bs.length = 8 ∧ z = DataBlocks.emit h [lengthRead block .sc bs] ∧
        out = .ok (.number (.ofInt (Buffer.unpack (Buffer.endian host.agent.littleEndian bs)))) := by
  obtain ⟨fn,_,_,_,go⟩ := public_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) (.bytes true) ins (.object o)
  have inner : msg.Available (enter h r fn) o := ok
  rw [go]
  cases out with
  | ok x =>
    simp only [ArrayPublic.observe,sample inner blockId]
    constructor
    · rintro ⟨_,⟨bs,len,rfl,eq⟩,rfl⟩
      exact ⟨bs,len,rfl,eq⟩
    · rintro ⟨bs,len,rfl,eq⟩
      exact ⟨_,⟨bs,len,rfl,eq⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,sample inner blockId]

theorem public_fixed (ins : Record r h true access)
    (ok : msg.Available h o) (fixedLength : msg.lengthBlock = none) :
    Exact dispatch h (fetch r (.object o) (.bytes true)) h (.number (.ofInt msg.capacity)) := by
  obtain ⟨fn,_,_,_,go⟩ := public_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) (.bytes true) ins (.object o)
  apply restore_exact go
  exact fun _ _ => fixed (h := enter h r fn) ok fixedLength

theorem public_limits (ins : Record r h true access) (ok : msg.Available h o) :
    Exact dispatch h (fetch r (.object o) (.maximum true)) h (.number (.ofInt msg.capacity)) ∧
    Exact dispatch h (fetch r (.object o) .growable) h (.boolean msg.lengthBlock.isSome) := by
  obtain ⟨f,_,_,_,a⟩ := public_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) (.maximum true) ins (.object o)
  obtain ⟨g,_,_,_,b⟩ := public_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) .growable ins (.object o)
  exact ⟨restore_exact a (fun _ _ => (limits (h := enter h r f) (δ := dispatch) ok).1),
    restore_exact b (fun _ _ => (limits (h := enter h r g) (δ := dispatch) ok).2)⟩

theorem public_local (ins : Record r h false access) (found : h.objects o = some c)
    (slot : c.buffer = some b) (kind : b.isShared = false) :
    Exact dispatch h (fetch r (.object o) (.bytes false)) h
      (.number (if b.detached then .zero else .ofInt b.byteLength)) ∧
    Exact dispatch h (fetch r (.object o) (.maximum false)) h (.number (.ofInt (maxByteLengthValue b))) ∧
    Exact dispatch h (fetch r (.object o) .detached) h (.boolean b.detached) ∧
    Exact dispatch h (fetch r (.object o) .resizable) h (.boolean (!b.fixed)) := by
  have g (k : Field) (ok : k.sharedFlag = false) :=
    public_iff (initial := initial) (opts := opts) (host := host)
      (policy := policy) k (show Record r h k.sharedFlag access by rw [ok]; exact ins) (.object o)
  obtain ⟨f1,_,_,_,a⟩ := g (.bytes false) rfl
  obtain ⟨f2,_,_,_,m⟩ := g (.maximum false) rfl
  obtain ⟨f3,_,_,_,d⟩ := g .detached rfl
  obtain ⟨f4,_,_,_,s⟩ := g .resizable rfl
  have vals (f : ObjectId) (last : Heap) (res : Outcome Value) :=
    local_values (h := enter h r f) (δ := dispatch) (z := last) (out := res) found slot kind
  exact ⟨restore_exact a (fun l v => (vals f1 l v).1),
    restore_exact m (fun l v => (vals f2 l v).2.1),
    restore_exact d (fun l v => (vals f3 l v).2.2.1),
    restore_exact s (fun l v => (vals f4 l v).2.2.2)⟩

theorem public_reject {k : Field} (ins : Record r h k.sharedFlag access) (bad : Rejected h recv k) :
    ∃ fn, ∀ z out, Runs dispatch h (fetch r recv k) z out ↔
      ArrayPublic.observe r fn (ReferenceRecords.failure .typeError) h z out := by
  obtain ⟨fn,_,_,_,go⟩ := public_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) k ins recv
  have reject : Rejected (enter h r fn) recv k := by
    cases recv <;> exact bad
  refine ⟨fn,fun z out => ?_⟩
  rw [go]
  cases out <;> simp only [ArrayPublic.observe,rejects reject,ReferenceRecords.failure]

end Field
end Ecma262.Runtime.BufferAudit

module

public import Ecma262.Runtime.BufferConstructors.Slots

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

namespace Growth
open DataBlocks Sharing Sharing.Grow
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {msg : Payload} {req : Request} {out : Outcome Value} {k : Nat}

def request (δ : Dispatch) (msg : Payload) (i n : Nat) : Request :=
  ⟨i,n,msg.capacity,δ.host.agent.littleEndian⟩

/-- A single-attempt candidate, for an observed eight-byte length.
Admissibility of that observation is checked separately by the memory
model. A refused reservation has only the preceding seq-cst read. -/
theorem first (r : Realm) (present : msg.Available h o) (grow : msg.lengthBlock = some i)
    (small : n < 2^53) (hook : δ.host.growBuffer o n = .done false) (fits : k < 2^64) :
    let q := request δ msg i n
    let observed := q.read h k
    let op := growSharedArrayBuffer r (.object o) (.number (Number.ofInt n))
    if n = k then Runs δ h op observed (.ok .undefined)
    else if n < k ∨ msg.capacity < n then Runs δ h op observed (.error (.fault .rangeError))
    else if δ.host.canAllocate observed (n-k) true then
      Runs δ h op (q.swap observed k) (.ok .undefined)
    else Runs δ h op observed (.error (.fault .rangeError)) := by
  intro q observed op
  split
  · rename_i same
    exact (standard r present grow small hook).mpr ⟨k,fits,.stop (.same same)⟩
  rename_i ne
  split
  · rename_i bad
    exact (standard r present grow small hook).mpr ⟨k,fits,.abrupt (.invalid ne bad)⟩
  rename_i valid
  have low : k < n := by omega
  have high : n ≤ msg.capacity := by omega
  split
  · rename_i allowed
    exact (standard r present grow small hook).mpr ⟨k,fits,.stop (.installed low high allowed)⟩
  · rename_i no
    exact (standard r present grow small hook).mpr ⟨k,fits,.abrupt (.failed low high (by
      exact Bool.eq_false_iff.mpr no))⟩

/-- The only modifying event in a completed retry loop is a final
successful exchange, with a strictly larger value and a fresh check
of the remaining byte delta at the heap immediately before it. -/
def Terminal (δ : Dispatch) (q : Request) (h : Heap) (k : Nat)
    (final : Heap) (out : Outcome Value) : Prop :=
  (final = h ∧ q.n = k ∧ out = .ok .undefined) ∨
  (final = h ∧ out = .error (.fault .rangeError) ∧ q.n ≠ k ∧
    (q.n < k ∨ q.cap < q.n ∨ δ.host.canAllocate h (q.n-k) true = false)) ∨
  (final = q.swap h k ∧ out = .ok .undefined ∧ k < q.n ∧ q.n ≤ q.cap ∧
    δ.host.canAllocate h (q.n-k) true = true)

theorem terminal (trace : Trace δ req h k final out) (fits : k < 2^64) :
    ∃ reads : List Nat, ∃ last, last < 2^64 ∧ Terminal δ req (reads.foldl req.read h) last final out := by
  induction trace with
  | stop step =>
    cases step with
    | same same => exact ⟨[],_,fits,.inl ⟨rfl,same,rfl⟩⟩
    | installed lo hi space => exact ⟨[],_,fits,.inr (.inr ⟨rfl,rfl,lo,hi,space⟩)⟩
  | abrupt step =>
    cases step with
    | invalid ne why =>
      exact ⟨[],_,fits,.inr (.inl ⟨rfl,rfl,ne,why.imp_right Or.inl⟩)⟩
    | failed lo _ no =>
      exact ⟨[],_,fits,.inr (.inl ⟨rfl,rfl,Nat.ne_of_gt lo,.inr (.inr no)⟩)⟩
  | @more result before after endHeap curr next step small tail ih =>
    obtain ⟨_,rfl,_⟩ := changed small step
    obtain ⟨reads,last,valid,ending⟩ := ih small
    exact ⟨next :: reads,last,valid,ending⟩

theorem finished (present : msg.Available h o) (grow : msg.lengthBlock = some i)
    (small : n < 2^53) (hook : δ.host.growBuffer o n = .done false)
    (run : Runs δ h (growSharedArrayBuffer r (.object o) (.number (Number.ofInt n))) final out) :
    let q := request δ msg i n
    ∃ reads : List Nat, reads ≠ [] ∧ ∃ last, last < 2^64 ∧
      Terminal δ q (reads.foldl q.read h) last final out := by
  obtain ⟨start,fit,trace⟩ := (standard r present grow small hook).mp run
  obtain ⟨later,last,valid,ending⟩ := terminal trace fit
  exact ⟨start :: later,by simp,last,valid,ending⟩

theorem preserves (present : msg.Available h o) (grow : msg.lengthBlock = some i)
    (small : n < 2^53) (hook : δ.host.growBuffer o n = .done false)
    (run : Runs δ h (growSharedArrayBuffer r (.object o) (.number (Number.ofInt n))) final out) :
    final.objects = h.objects ∧ final.sharedBlocks = h.sharedBlocks ∧ msg.Available final o := by
  obtain ⟨reads,_,last,_,ending⟩ := finished present grow small hook run
  let q := request δ msg i n
  have unchanged (xs : List Nat) (s : Heap) :
      (xs.foldl q.read s).objects = s.objects ∧ (xs.foldl q.read s).sharedBlocks = s.sharedBlocks := by
    induction xs generalizing s with
    | nil => exact ⟨rfl,rfl⟩
    | cons v vs ih => exact ih (q.read s v)
  have eq : final.objects = h.objects ∧ final.sharedBlocks = h.sharedBlocks := by
    rcases ending with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> exact unchanged reads h
  refine ⟨eq.1,eq.2,?_⟩
  unfold Payload.Available Payload.Holds
  rw [eq.1,eq.2]
  exact present

theorem length_read (present : msg.Available h o) (grow : msg.lengthBlock = some i)
    (r : Realm) (args : List Value) :
    Runs δ h (arrayBufferMethod r (.byteLength true) (.object o) args) final out ↔
    ∃ bs : Memory.Bytes, bs.length = 8 ∧ final = emit h [lengthRead i .sc bs] ∧
      out = .ok (.number (Number.ofInt (Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs)))) := by
  simp only [arrayBufferMethod,Bind.bind]
  rw [receiver_iff present]
  simp only [msg.shared.2.1,Bool.false_eq_true,ite_false,ite_true]
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,read,last⟩
    obtain ⟨bs,valid,rfl,rfl⟩ := (Payload.growable present grow .sc).mp read
    cases last
    exact ⟨bs,valid,rfl,rfl⟩
  · rintro ⟨bs,valid,rfl,rfl⟩
    exact ⟨_,_,(Payload.growable present grow .sc).mpr ⟨bs,valid,rfl,rfl⟩,.done⟩

end Growth
end Ecma262.Runtime.BufferConstructors

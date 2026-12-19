module

public import Ecma262.Runtime.BufferPublic
public import Ecma262.Runtime.BufferConstructors.Growth
public import Ecma262.Runtime.BigIntAudit.Width

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open EnvironmentRecords (required_iff no_required)
open DataBlocks (rangeTest in_range)

/-- The exact block access made after an unhandled hook. A correctly
initialized growable payload has size 8, but no heap-stability assumption
about arbitrary host code is needed for this operational criterion. -/
def Live (o : ObjectId) (h : Heap) (i cap : Nat) :=
  ∃ c b size, h.objects o = some c ∧ c.buffer = some b ∧
    b.maxByteLength = some cap ∧ b.byteLengthBlock = some (.shared i size) ∧ 8 ≤ size

private def readBlock (block : DataBlock) :=
  getRawBytesFromSharedBlock block 0 .u64 true .sc

private def exchange (block : DataBlock) (expected replacement : Bytes) :=
  atomicCompareExchangeInSharedBlock block 0 8 expected replacement

private theorem read_block (fits : 8 ≤ size) :
    readBlock (.shared i size) = readBlock (.shared i 8) := by
  change Program.bind (rangeTest (.shared i size) 0 8) _ = _
  rw [in_range (show 0 + 8 ≤ (DataBlock.shared i size).size from fits)]
  rfl

private theorem exchange_block (fits : 8 ≤ size) :
    exchange (.shared i size) bs next = exchange (.shared i 8) bs next := by
  change Program.bind (rangeTest (.shared i size) 0 8) _ = _
  rw [in_range (show 0 + 8 ≤ (DataBlock.shared i size).size from fits)]
  rfl

private def inspectBlock (block : DataBlock) (little : Bool) (n cap : Nat) : Program Value := do
  let initial ← readBlock block
  let replacement := encodeLength n little
  Program.repeatFrom initial fun expected => do
    let current ← decodeLength expected little
    match growthStep current n cap with
    | .unchanged => return .inr .undefined
    | .invalid => .raise .rangeError
    | .compareExchange delta =>
      reserveBytes delta true
      let observed ← exchange block expected replacement
      if Buffer.byteListEqual observed expected then return .inr .undefined
      return .inl observed

private theorem normalize (fits : 8 ≤ size) :
    inspectBlock (.shared i size) little n cap = start ⟨i,n,cap,little⟩ := by
  simp only [inspectBlock,read_block fits,exchange_block fits]
  rfl

private theorem block_iff {block : DataBlock} :
    Runs δ h (inspectBlock block little n cap) final out ↔
    ∃ i size, block = .shared i size ∧ 8 ≤ size ∧ Start δ ⟨i,n,cap,little⟩ h final out := by
  constructor
  · intro run
    cases block with
    | packed block =>
      obtain ⟨xs,rfl⟩ := LocalBytes.represented block
      obtain ⟨_,_,bad,_⟩ := Conventions.steps_iff.mp run
      exact False.elim (no_required bad)
    | shared i size =>
      by_cases fits : 8 ≤ size
      · rw [normalize fits] at run
        exact ⟨_,_,rfl,fits,start_iff.mp run⟩
      obtain ⟨_,_,bad,_⟩ := Conventions.steps_iff.mp run
      change Runs δ _ (Program.bind (rangeTest (.shared i size) 0 8) _) _ _ at bad
      obtain ⟨_,_,impossible,_⟩ := Conventions.steps_iff.mp bad
      unfold rangeTest at impossible
      rw [ite_eq_left (show 0 + 8 > (DataBlock.shared i size).size from Nat.lt_of_not_ge fits)] at impossible
      exact False.elim (no_required impossible)
  · rintro ⟨_,_,rfl,fits,go⟩
    rw [normalize fits]
    exact start_iff.mpr go

theorem live_iff :
    Runs δ h (fallback o n) final out ↔
      ∃ i cap, Live o h i cap ∧ Start δ ⟨i,n,cap,δ.host.agent.littleEndian⟩ h final out := by
  constructor
  · intro go
    cases go with
    | step agent tail =>
      obtain ⟨heq,rfl⟩ := local_step agent
      rw [heq] at tail
      cases tail with
      | step get rest =>
        obtain ⟨c,found,rfl,rfl⟩ := local_step get
        change Runs δ _ (Program.bind (required c.buffer) (fun b =>
          match b.maxByteLength with
          | some cap => Program.bind (required b.byteLengthBlock) (fun block =>
            inspectBlock block δ.host.agent.littleEndian n cap)
          | _ => required none)) final out at rest
        obtain ⟨b,slot,body⟩ := required_iff.mp rest
        cases capEq : b.maxByteLength with
        | none =>
          simp only [capEq] at body
          exact False.elim (no_required body)
        | some cap =>
          simp only [capEq] at body
          obtain ⟨block,handle,step⟩ := required_iff.mp body
          obtain ⟨i,size,rfl,fits,trace⟩ := block_iff.mp step
          exact ⟨i,cap,⟨_,_,_,found,slot,capEq,handle,fits⟩,trace⟩
  · rintro ⟨i,cap,⟨c,b,size,found,slot,capEq,handle,fits⟩,trace⟩
    refine .step .agent (.step (.read found) ?_)
    simp only [Program.bind,slot]
    refine .step .resolve ?_
    simp only [Program.bind,capEq,handle]
    exact .step .resolve (block_iff.mpr ⟨_,_,rfl,fits,trace⟩)

end Ecma262.Runtime.BufferGrowth

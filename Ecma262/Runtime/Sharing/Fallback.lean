module

public import Ecma262.Runtime.Sharing.Grow
public import Ecma262.Runtime.BufferHook
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.Sharing.Grow
open Memory Buffer DataBlocks

variable {r : Request} {h mid final : Heap} {δ : Dispatch} {n k cap i : Nat}
  {out : Outcome Value} {obj : ObjectId} {msg : Payload}

def Start (δ : Dispatch) (r : Request) (h final : Heap) (out : Outcome Value) :=
  ∃ n, n < 2^64 ∧ Trace δ r (r.read h n) n final out

def start (r : Request) : Program Value := do
  let bs ← getRawBytesFromSharedBlock (.shared r.block 8) 0 .u64 true .sc
  Program.repeatFrom bs (iteration r)

theorem start_iff : Runs δ h (start r) final out ↔ Start δ r h final out := by
  constructor
  · intro run
    cases run with
    | step readBytes tail =>
      obtain ⟨bs,size,rfl,rfl⟩ := DataBlocks.evidence readBytes
      refine ⟨r.value bs,r.bound size,?_⟩
      unfold Request.read
      apply (repeats_iff (r.bound size)).mp
      rw [r.inverse size]
      exact Conventions.repeat_iff.mp tail
  · rintro ⟨n,fit,trace⟩
    exact .step (.recordRead (chosen := r.raw n) (r.size n))
      (.loop ((repeats_iff fit).mpr trace) .done)

def fallback (obj : ObjectId) (n : Nat) : Program Value := do
  let little ← agentLittleEndian
  let slots ← bufferSlots obj
  let some cap := slots.maxByteLength | required none
  let block ← required slots.byteLengthBlock
  let initial ← getRawBytesFromSharedBlock block 0 .u64 true .sc
  let replacement := encodeLength n little
  Program.repeatFrom initial fun expected => do
    let current ← decodeLength expected little
    match growthStep current n cap with
    | .unchanged => return .inr .undefined
    | .invalid => .raise .rangeError
    | .compareExchange delta =>
      reserveBytes delta true
      let observed ← atomicCompareExchangeInSharedBlock block 0 8 expected replacement
      if byteListEqual observed expected then return .inr .undefined
      return .inl observed

def afterIndex (obj : ObjectId) (n : Nat) : Program Value := do
  if ← hostGrowSharedArrayBuffer obj n then return .undefined
  fallback obj n

def afterReceiver (r : Realm) (v : Value) (input : ObjectId × BufferSlots) : Program Value := do
  let (o,b) := input
  let some _ := b.maxByteLength | .raise .typeError
  let n ← interpret (toIndex r.options v)
  afterIndex o n

theorem factor (realm : Realm) (recv v : Value) :
    growSharedArrayBuffer realm recv v =
      Program.bind (arrayBufferReceiver recv true) (afterReceiver realm v) := rfl

theorem fallback_iff (available : msg.Available h obj) (grow : msg.lengthBlock = some i) :
    Runs δ h (fallback obj n) final out ↔
    Start δ ⟨i,n,msg.capacity,δ.host.agent.littleEndian⟩ h final out := by
  obtain ⟨_,c,found,slot⟩ := available
  rw [←start_iff]
  constructor
  · intro run
    cases run with
    | step agent tail =>
      obtain ⟨heq,rfl⟩ := local_step agent
      rw [heq] at tail
      cases tail with
      | step get rest =>
        obtain ⟨cell,read,rfl,rfl⟩ := local_step get
        have same := Option.some.inj (read.symm.trans found)
        subst cell
        simp only [Program.bind,slot] at rest
        cases rest with
        | step slots next =>
          obtain ⟨rfl,rfl⟩ := DataBlocks.evidence slots
          simp only [Program.bind,Payload.slots,grow] at next
          cases next with
          | step resolve last =>
            obtain ⟨rfl,rfl⟩ := DataBlocks.evidence resolve
            exact last
  · intro run
    refine .step .agent (.step (.read found) ?_)
    simp only [Program.bind,slot]
    refine .step .resolve ?_
    simp only [Program.bind,Payload.slots,grow]
    exact .step .resolve run

theorem bounded {cfg : RealmOptions} {v : Value}
    (run : Runs δ h (interpret (toIndex cfg v)) final (.ok k)) : k < 2^53 := by
  unfold toIndex at run
  simp only [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,interpret_bind] at run
  rcases Conventions.question_iff.mp run with ⟨_,z,_,next⟩|⟨_,_,bad⟩
  · cases z with
    | inf => cases next
    | finite z =>
      change Runs _ _ (interpret (if 0 ≤ z ∧ z < 2^53 then pure z.toNat else .raise .rangeError))
        _ _ at next
      split at next <;> cases next
      omega
  · contradiction

/-- Host actions can have effects. Only the unhandled branch uses
the shared length block, in the heap returned by the hook. -/
inductive Resolution (δ : Dispatch) (obj : ObjectId) (i n cap : Nat) (h : Heap) :
    Heap → Outcome Value → Prop
  | handled {after} (yes : Runs δ h (hostGrowSharedArrayBuffer obj n) after (.ok true)) :
      Resolution δ obj i n cap h after (.ok .undefined)
  | refused {after e} (thrown : Runs δ h (hostGrowSharedArrayBuffer obj n) after (.error e)) :
      Resolution δ obj i n cap h after (.error e)
  | unhandled {after last res} (no : Runs δ h (hostGrowSharedArrayBuffer obj n) after (.ok false))
      (trace : Start δ ⟨i,n,cap,δ.host.agent.littleEndian⟩ after last res) :
      Resolution δ obj i n cap h last res

theorem resolution_iff (grow : msg.lengthBlock = some i)
    (stable : ∀ after, Runs δ h (hostGrowSharedArrayBuffer obj n) after (.ok false) →
      msg.Available after obj) :
    Runs δ h (afterIndex obj n) final out ↔ Resolution δ obj i n msg.capacity h final out := by
  unfold afterIndex
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨after,ok,hook,tail⟩|⟨e,thrown,rfl⟩
    · cases ok
      · exact .unhandled hook ((fallback_iff (stable _ hook) grow).mp tail)
      · cases tail
        exact .handled hook
    · exact .refused thrown
  · intro res
    cases res with
    | handled yes => exact yes.bind_normal .done
    | refused thrown => exact thrown.bind_abrupt
    | unhandled no trace =>
      exact no.bind_normal ((fallback_iff (stable _ no) grow).mpr trace)

theorem receiver_iff (available : msg.Available h obj) {body : ObjectId × BufferSlots → Program Value} :
    Runs δ h (Program.bind (arrayBufferReceiver (.object obj) true) body) final out ↔
      Runs δ h (body (obj,msg.slots)) final out := by
  obtain ⟨_,c,found,slot⟩ := available
  constructor
  · intro run
    cases run with
    | step get rest =>
      obtain ⟨cell,read,rfl,rfl⟩ := local_step get
      have same := Option.some.inj (read.symm.trans found)
      subst cell
      simp only [Program.bind,slot,msg.shared.1] at rest
      exact rest
  · intro run
    refine .step (.read found) ?_
    simp only [Program.bind,slot,msg.shared.1]
    exact run

/-- Receiver checks, ToIndex (including arbitrary coercion effects),
host choice and all finite interleavings of failed compare-exchanges.
Only the identity of the shared backing must survive the unhandled path. -/
theorem grow_iff (realm : Realm) (v : Value) (available : msg.Available h obj)
    (grow : msg.lengthBlock = some i)
    (stable : ∀ mid n after, Runs δ h (interpret (toIndex realm.options v)) mid (.ok n) →
      Runs δ mid (hostGrowSharedArrayBuffer obj n) after (.ok false) → msg.Available after obj) :
    Runs δ h (growSharedArrayBuffer realm (.object obj) v) final out ↔
    (∃ e, Runs δ h (interpret (toIndex realm.options v)) final (.error e) ∧ out = .error e) ∨
    (∃ mid n, Runs δ h (interpret (toIndex realm.options v)) mid (.ok n) ∧ n < 2^53 ∧
      Resolution δ obj i n msg.capacity mid final out) := by
  rw [factor,receiver_iff available]
  simp only [afterReceiver,Payload.slots,grow]
  constructor
  · intro run
    rcases Conventions.question_iff.mp run with ⟨mid,n,index,rest⟩|abrupt
    · exact .inr ⟨mid,n,index,bounded index,
        (resolution_iff grow fun after => stable mid n after index).mp rest⟩
    · exact .inl abrupt
  · rintro (⟨_,bad,rfl⟩|⟨mid,n,index,_,steps⟩)
    · exact bad.bind_abrupt
    · exact index.bind_normal ((resolution_iff grow fun after => stable mid n after index).mpr steps)

end Ecma262.Runtime.Sharing.Grow

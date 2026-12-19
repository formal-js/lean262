module

public import Ecma262.Runtime.Sharing.Fallback
public import Ecma262.IndexProof.Numeral

@[expose] public section

namespace Ecma262.Runtime.Sharing.Grow
open Memory Buffer DataBlocks
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r : Request} {h mid final : Heap} {δ : Dispatch} {n k cap i : Nat}
  {out : Outcome Value} {obj : ObjectId} {msg : Payload}

theorem index_number (cfg : RealmOptions) (ok : n < 2^53) :
    toIndex cfg (.number (Number.ofInt n)) = .done n := by
  obtain ⟨m,eq⟩ := Index.representable n (Nat.le_of_lt ok)
  rw [Index.exact_integer eq]
  let z := (Number.finite false m).intForBits
  have val : z = n := by
    change ((Number.ticks m / Number.scale : Nat) : Int) = _
    rw [eq,Nat.mul_div_cancel _ (show 0 < Number.scale from Nat.pow_pos (by decide : 0 < 2))]
  have integer : toIntegerOrInfinity cfg (.number (.finite false m)) = .done (.finite z) := rfl
  unfold toIndex
  rw [integer,val]
  simp only [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,Eval.bind,Int.toNat_natCast]
  rw [ite_eq_left (by omega)]
  rfl

theorem standard (realm : Realm) (available : msg.Available h obj)
    (grow : msg.lengthBlock = some i) (ok : n < 2^53)
    (defaultHook : δ.host.growBuffer obj n = .done false) :
    Runs δ h (growSharedArrayBuffer realm (.object obj) (.number (Number.ofInt n))) final out ↔
    Start δ ⟨i,n,msg.capacity,δ.host.agent.littleEndian⟩ h final out := by
  rw [factor,receiver_iff available]
  simp only [afterReceiver,Payload.slots,grow,index_number _ ok]
  change Runs _ _ (afterIndex obj n) _ _ ↔ _
  rw [resolution_iff grow (fun after no => by
    cases ((BufferHook.default_grow defaultHook).mp no).1
    exact available)]
  constructor
  · intro res
    cases res with
    | handled yes => have bad := ((BufferHook.default_grow defaultHook).mp yes).2; cases bad
    | refused thrown => have bad := ((BufferHook.default_grow defaultHook).mp thrown).2; cases bad
    | unhandled no trace =>
      cases ((BufferHook.default_grow defaultHook).mp no).1
      exact trace
  · exact fun trace => .unhandled ((BufferHook.default_grow defaultHook).mpr ⟨rfl,rfl⟩) trace

/-- The observed value changes on every failed comparison. The local
semantics alone does not say whether a value can decrease. -/
theorem changed (fits : k < 2^64)
    (a : Attempt δ r h n mid (.ok (.inl (r.raw k)))) :
    n ≠ k ∧ mid = r.read h k ∧ n < r.n ∧ r.n ≤ r.cap ∧
    δ.host.canAllocate h (r.n-n) true = true := by
  generalize eq : r.raw k = bs at a
  cases a with
  | retry low high space ok diff =>
    cases (r.inj fits ok).mp eq
    exact ⟨Ne.symm diff,rfl,low,high,space⟩

/-- A change after the initial length read can make an originally
permitted request fail. Both comparisons are read-only in this case. -/
theorem overtaken (realm : Realm) (available : msg.Available h obj)
    (grow : msg.lengthBlock = some i) (ok : n < 2^53)
    (defaultHook : δ.host.growBuffer obj n = .done false)
    (a : k < n) (b : n < j) (bound : j ≤ msg.capacity) (limit : j < 2^64)
    (req : r = ⟨i,n,msg.capacity,δ.host.agent.littleEndian⟩)
    (space : δ.host.canAllocate (r.read h k) (n-k) true = true) :
    Runs δ h (growSharedArrayBuffer realm (.object obj) (.number (Number.ofInt n)))
      (r.read (r.read h k) j) (.error (.fault .rangeError)) := by
  rw [standard realm available grow ok defaultHook,←req]
  subst r
  exact ⟨k,by omega,.more (.retry a (Nat.le_trans (Nat.le_of_lt b) bound) space limit (by omega))
    limit (.abrupt (.invalid (Nat.ne_of_lt b) (.inl b)))⟩

end Ecma262.Runtime.Sharing.Grow

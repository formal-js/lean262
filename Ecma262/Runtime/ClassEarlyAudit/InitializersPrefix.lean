module

public import Ecma262.Runtime.ArrowAudit.Initializers

@[expose] public section

namespace Ecma262.Runtime.ClassEarlyAudit.Initializers
open Runner
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h live final : Heap} {fn recv : ObjectId}


/-- A prefix ending *before* an ordinary nested [[Call]]. The prefix
retains the precise continuation, including error handling and the
pending restoration of the outer constructor's caller. There is no
suspension-propagation rule across an invocation in Runs or Suspends. -/
inductive BeforeCall (δ : Dispatch) (live : Heap) (fn recv : ObjectId)
    (next : Outcome Value → Program α) : Heap → Program α → Prop where
  | here : BeforeCall δ live fn recv next live
      (.step (.invoke fn (.call (.object recv) [])) next)
  | step {h : Heap} (exec : Executes δ h cmd mid result)
      (tail : BeforeCall δ live fn recv next mid (k result)) :
      BeforeCall δ live fn recv next h (.step cmd k)

theorem BeforeCall.complete {p : Program α} {next : Outcome Value → Program α}
    {cell : Cell} {body : Program Value} {result : Outcome Value} {mid : Heap} {out : Outcome α}
    (start : BeforeCall δ live fn recv next h p)
    (found : live.objects fn = some cell)
    (method : δ.body live.contexts fn cell (.call (.object recv) []) = some body)
    (invoke : Runs δ live body mid result) (finish : Runs δ mid (next result) final out) :
    Runs δ h p final out := by
  induction start with
  | here => exact .step (.invoke found method invoke) finish
  | step exec _ ih => exact .step exec ih

structure Pending (δ : Dispatch) (fn : ObjectId) (h : Heap) (p : Program α) : Type 1 where
  live : Heap
  supply : Supply
  recv : ObjectId
  next : Outcome Value → Program α
  prefixProof : BeforeCall δ live fn recv next h p

/-- Only positive results are used. All earlier steps must be real
Executes derivations. The next command must invoke exactly this field's
function with an object receiver and an empty list of arguments. -/
def seek (δ : Dispatch) (frames : Frames δ) (fn : ObjectId) :
    Nat → Supply → (h : Heap) → (p : Program α) → Except String (Pending δ fn h p)
  | 0, _, _, _ => .error "constructor prefix budget exhausted"
  | _+1, s, h, .step (.invoke target (.call (.object recv) [])) k =>
    if same : target = fn then
      .ok ⟨h,s,recv,k,by subst target; exact .here⟩
    else .error "unexpected earlier [[Call]]"
  | n+1, s, h, .step cmd k => do
    let a ← Segment.dispatch δ frames (evaluateWith δ frames n) n s h cmd
    let b ← seek δ frames fn n a.next a.heap (k a.result)
    return ⟨b.live,b.supply,b.recv,b.next,.step a.proof b.prefixProof⟩
  | _+1, _, _, _ => .error "no field call on the straight-line constructor prefix"

end Ecma262.Runtime.ClassEarlyAudit.Initializers

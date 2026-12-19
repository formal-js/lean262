module

public import Ecma262.Runtime.WeakContinuity.Extended.Replay
public import Ecma262.Runtime.Recording.Steps

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity.Extended
open WeakProcessing WeakModel

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- Only genuine command effects relevant to the projected state are
recorded, plus boundaries where cleanup is entered or reported. -/
def emit : Recording.Emitter Event
  | _, h, .write o c, _, _, _ => [.replace o (h.objects o) c]
  | _, _, .newIntrinsic o c, _, _, _ => [.replace o none c]
  | _, _, .newObject c, _, .ok o, _ => [.replace o none c]
  | _, _, .keepAlive v, _, _, _ => [.keep v]
  | _, _, .derefTarget v, _, out, _ => [.read v out]
  | _, _, .clearKept, _, _, _ => [.clear]
  | _, _, .chooseCleared .., _, _, _ | _, _, .cleanupError .., _, _, _ => [.cleanup]
  | _, _, _, _, _, _ => []

variable {δ : Dispatch} {h f : Heap} {es : List Event} {out : Outcome α}
    {p : Program α} {op : Command α} {xs : Targets}

theorem primitive (leaf : Recording.leaf op = true) (exec : Executes δ h op f out) :
    Replay δ (view h) (emit h op f out none) (view f) := by
  cases exec <;> first
    | exact .nil
    | contradiction
    | exact .cons rfl .nil
    | exact .cons trivial .nil
    | exact .cons (by assumption) .nil

/-- Induction includes host dispatch, nested async starts and resumptions,
generator drives, loops, suspensions and abrupt exits. Context or stack
changes do not affect this projection, even at a suspension point. -/
theorem replay (run : Recording.Runs @emit δ h p f out es) :
    Replay δ (view h) es (view f) := by
  induction run using Recording.Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ log _ => Replay δ (view a) log (view b))
    (motive_3 := fun {_} a _ b _ _ log _ => Replay δ (view a) log (view b))
    (motive_4 := fun a _ _ _ b log _ => Replay δ (view a) log (view b))
    (motive_5 := fun {_} a _ b _ log _ => Replay δ (view a) log (view b))
  all_goals first
    | exact .nil
    | assumption
    | apply Replay.append <;> assumption
    | skip
  case saveGenerator => exact id
  case leaf direct cmd => exact primitive direct cmd
  case generatorPause _ _ _ _ _ _ _ _ _ _ _ ih =>
    unfold Heap.pauseGenerator
    split <;> exact ih
  case growBuffer allowed ih => cases allowed <;> exact ih

theorem nested_mask (run : Recording.Runs @emit (obliviousDispatch δ xs) h p f out es)
    (observed : Event.read v result ∈ es) (member : v ∈ xs) :
    result = .ok .undefined := by
  rw [(replay run).answer observed]
  simp [Dispatch.derefResult,obliviousDispatch,member]

theorem kept (run : Recording.Runs @emit δ h p f out es)
    (uninterrupted : Event.clear ∉ es) :
    f.keptAlive = h.keptAlive ++ es.filterMap (addition δ) :=
  (replay run).kept uninterrupted

theorem preserved (run : Recording.Runs @emit δ h p f out es) (auth : Authorized es) :
    Frame h f :=
  (replay run).frame auth

end Ecma262.Runtime.WeakContinuity.Extended

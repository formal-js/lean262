module

public import Ecma262.Runtime.TypedAllocationAuditAccessor
public import Ecma262.Runtime.Recording.Pauses

@[expose] public section

namespace Ecma262.Runtime.TypedAllocationAudit
open WeakContinuity.Extended
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {δ : Dispatch} {h f mid : Heap} {p : Program α} {out : Outcome α}
    {o i : ObjectId} {es : List Event} {point : SuspensionPoint}
    {resume : Outcome Value → Program α}

theorem replay_pause (run : Recording.Suspends @emit δ h p f point resume es) :
    Replay δ (view h) es (view f) := by
  induction run using Recording.Suspends.rec
    (motive_1 := fun {_} a _ b _ log _ => Replay δ (view a) log (view b))
    (motive_2 := fun {_ _} a _ _ b _ log _ => Replay δ (view a) log (view b))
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

/-- Histories may end in an unresumed suspension. No subsequent
completion or fairness property is assumed. -/
theorem paused_history (pause : Suspends δ h p f point resume) :
    ∃ es, Recording.Suspends @emit δ h p f point resume es ∧ (es.filterMap created).Nodup ∧
      ∀ id, id ∈ es.filterMap created ↔ h.objects id = none ∧ f.objects id ≠ none := by
  obtain ⟨es,log⟩ := Recording.record_pause @emit pause
  exact ⟨es,log,unique (replay_pause log),fun _ => new_iff (replay_pause log)⟩

/-- Jobs or callbacks can execute between a pause and a subsequent
invocation. No previously occupied identity becomes fresh or occurs
twice in the combined allocation log. -/
theorem interleaved {q : Program β} {answer : Outcome β} {later : Heap}
    {r : Program γ} {value : Outcome γ}
    (pause : Suspends δ h p mid point resume)
    (work : Runs δ mid q later answer) (next : Runs δ later r f value) :
    ∃ xs ys zs, Recording.Suspends @emit δ h p mid point resume xs ∧
      Recording.Runs @emit δ mid q later answer ys ∧ Recording.Runs @emit δ later r f value zs ∧
      ((xs ++ ys ++ zs).filterMap created).Nodup ∧
      ∀ id, id ∈ (xs ++ ys ++ zs).filterMap created ↔ h.objects id = none ∧ f.objects id ≠ none := by
  obtain ⟨xs,a⟩ := Recording.record_pause @emit pause
  obtain ⟨ys,b⟩ := Recording.record @emit work
  obtain ⟨zs,c⟩ := Recording.record @emit next
  have all := ((replay_pause a).append (replay b)).append (replay c)
  exact ⟨xs,ys,zs,a,b,c,unique all,fun _ => new_iff all⟩

open TypedConstructors
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {e other : Buffer.Element} {src fn : ObjectId}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An accessor can abort typed array construction after the view was
allocated. Every allocation during the accessor is distinct from that
view. Both the reservation and all callback allocations survive unwinding. -/
theorem failed_history {v : Value}
    (typed : Record r h e) (live : h.objects src = some (source r fn))
    (free : h.objects o = none)
    (run : Runs dispatch (stagedSource h r e o) (call (.object fn) (.object src) []) f
      (.error (.thrown v))) (args : List Value) :
    let final := {f with contexts := h.contexts}
    ∃ xs ys, Recording.Runs @emit dispatch (stagedSource h r e o)
        (call (.object fn) (.object src) []) f (.error (.thrown v)) xs ∧
      Recording.Runs @emit dispatch h (construct (r.typedConstructor e) (.object src :: args))
        final (.error (.thrown v)) ys ∧
      o ∉ xs.filterMap created ∧ o ∈ ys.filterMap created ∧
      (ys.filterMap created).Nodup ∧
      (∀ i ∈ xs.filterMap created, i ∈ ys.filterMap created) ∧
      (∀ i ∈ ys.filterMap created, final.objects i ≠ none) := by
  obtain ⟨xs,inner,_,inside⟩ := allocation_history run
  obtain ⟨ys,full,distinct,outside⟩ := allocation_history (accessor_failure typed live free run args)
  have hit : (stagedSource h r e o).objects o ≠ none := by
    simp [stagedSource,Heap.get_set]
  refine ⟨xs,ys,inner,full,fun bad => hit ((inside _).mp bad).1,
    (outside o).mpr ⟨free,retained (f := f) run hit⟩,distinct,?_,fun j mem => ((outside j).mp mem).2⟩
  intro j mem
  obtain ⟨vacant,used⟩ := (inside j).mp mem
  have ne : j ≠ o := by rintro rfl; contradiction
  exact (outside j).mpr ⟨(Heap.get_other _ _ _ _ ne).symm.trans vacant,used⟩

end Ecma262.Runtime.TypedAllocationAudit

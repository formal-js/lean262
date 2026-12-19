module

public import Ecma262.Runtime.Finalization.Step

@[expose] public section

namespace Ecma262.Runtime.Finalization
open EnvironmentRecords (required_iff finish_iff)
open CollectionKeys.Methods (write_at)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- A visit starts immediately before selection and ends with the
completion of the saved callback. The selected occurrence can be
recovered even when the callback mutates or empties the registry. -/
structure Visit where
  before : Heap
  after : Heap
  result : Outcome Value

inductive Visits (δ : Dispatch) (o : ObjectId) (browser : Bool) (cb : JobCallback) :
    Heap → List Visit → Heap → Outcome Unit → Prop where
  | stop (present : At h o) : Visits δ o browser cb h [] h (.ok ())
  | abrupt (run : Call δ o browser cb h f (.error e)) :
    Visits δ o browser cb h [⟨h,f,.error e⟩] f (.error e)
  | more (run : Call δ o browser cb h m (.ok x)) (tail : Visits δ o browser cb m vs f out) :
    Visits δ o browser cb h (⟨h,m,.ok x⟩::vs) f out

variable {δ : Dispatch} {h m f : Heap} {o : ObjectId} {browser : Bool}
    {c : Cell} {s : FinalizationSlots} {cb : JobCallback} {e : Abrupt}
    {x : Value} {i : Nat} {cell : FinalizationCell}

variable {visits : List Visit} {out : Outcome Unit}

theorem Visits.executed (walk : Visits δ o browser cb h visits f out) :
    Repeats δ h () (step o browser cb) f out := by
  induction walk with
  | stop present => exact .stop (observe_step.mpr (.inl ⟨present,rfl,rfl⟩))
  | abrupt run => exact .abrupt (observe_step.mpr (.inr (.inr ⟨_,run,rfl⟩)))
  | more run _ ih => exact .more (observe_step.mpr (.inr (.inl ⟨_,run,rfl⟩))) ih

theorem visits_iff :
    Repeats δ h () (step o browser cb) f out ↔
      ∃ vs, Visits δ o browser cb h vs f out := by
  constructor
  · intro run
    refine EnvironmentRecords.iterate (fun h _ f out => ∃ vs, Visits δ o browser cb h vs f out)
      ?_ ?_ ?_ run
    · intro _ _ _ _ done
      rcases observe_step.mp done with ⟨present,rfl,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩ <;> cases eq
      exact ⟨_,.stop present⟩
    · intro _ _ _ _ failed
      rcases observe_step.mp failed with ⟨_,_,eq⟩|⟨_,_,eq⟩|⟨_,run,eq⟩ <;> cases eq
      exact ⟨_,.abrupt run⟩
    · intro _ _ _ _ _ _ first ih
      rcases observe_step.mp first with ⟨_,_,eq⟩|⟨_,run,eq⟩|⟨_,_,eq⟩ <;> cases eq
      obtain ⟨_,rest⟩ := ih
      exact ⟨_,.more run rest⟩
  · rintro ⟨_,walk⟩; exact walk.executed

/-- This relation reads the callback exactly once. Browser job callback
hooks are selected using the initial registry realm. -/
def Cleanup (δ : Dispatch) (o : ObjectId) (h : Heap) (vs : List Visit)
    (f : Heap) (out : Outcome Unit) : Prop :=
  ∃ c s, h.objects o = some c ∧ c.finalization = some s ∧
    Visits δ o (c.realm.any Realm.browser) s.callback h vs f out

theorem cleanup_iff :
    Runs δ h (cleanupFinalizationRegistry o) f out ↔ ∃ vs, Cleanup δ o h vs f out := by
  change Runs _ _ (Program.bind (read o) fun c => Program.bind (required c.finalization) fun s =>
    Program.repeatFrom () (step o (c.realm.any Realm.browser) s.callback)) _ _ ↔ _
  simp only [read_cell,required_iff,Conventions.repeat_iff,visits_iff,Cleanup]
  constructor
  · rintro ⟨c,live,s,slot,vs,walk⟩; exact ⟨vs,c,s,live,slot,walk⟩
  · rintro ⟨vs,c,s,live,slot,walk⟩; exact ⟨c,live,s,slot,vs,walk⟩

theorem Visits.each (walk : Visits δ o browser cb h visits f out) (seen : a ∈ visits) :
    Call δ o browser cb a.before a.after a.result := by
  induction walk with
  | stop => contradiction
  | abrupt run => simp only [List.mem_singleton] at seen; subst a; exact run
  | more run _ ih =>
    rcases List.mem_cons.mp seen with rfl|later
    · exact run
    · exact ih later

theorem Visits.last_error (walk : Visits δ o browser cb h visits f (.error e)) :
    ∃ prior last, visits = prior ++ [⟨last,f,.error e⟩] ∧
      Call δ o browser cb last f (.error e) ∧ ∀ a ∈ prior, ∃ v, a.result = .ok v := by
  generalize eq : (Except.error e : Outcome Unit) = result at walk
  induction walk with
  | stop => contradiction
  | abrupt run => cases eq; exact ⟨[],_,rfl,run,by simp⟩
  | more run _ ih =>
    obtain ⟨prior,last,rfl,failed,normal⟩ := ih eq
    refine ⟨_ :: prior,last,rfl,failed,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact ⟨_,rfl⟩
    · exact normal _ mem

end Ecma262.Runtime.Finalization

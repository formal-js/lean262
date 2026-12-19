module

public import Ecma262.Runtime.ZipAudit.Strict

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {δ : Dispatch} {h mid final : Heap} {z next : ZipState}
    {keys : List Key} {values : List Value} {v : Value} {out : Outcome Value}

/-- Write exactly one data property per selected key. Unequal lengths
are not silently truncated by this description. -/
def writeKeys (o : ObjectId) : List Key → List Value → Program Value
  | [], [] => .done (.object o)
  | k :: ks, x :: xs => Program.bind (createDataPropertyOrThrow o k x) fun _ => writeKeys o ks xs
  | _, _ => required none

private def writePairs (o : ObjectId) (pairs : List (Key × Value)) : Program Value := do
  for (k,v) in pairs do createDataPropertyOrThrow o k v
  return .object o

private theorem writes (obj : ObjectId) (same : keys.length = values.length) :
    writePairs obj (keys.zip values) = writeKeys obj keys values := by
  induction keys generalizing values with
  | nil => cases values <;> first | rfl | contradiction
  | cons k keys ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      simp only [writePairs,List.zip_cons_cons,List.forIn_cons,writeKeys,
        show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
      congr 1
      funext u
      exact ih (Nat.succ.inj same)

theorem finish_keyed (r : Realm) (same : keys.length = values.length) :
    finishResults r (some keys) values =
      Program.bind (ordinaryObjectCreate none) (fun o => writeKeys o keys values) := by
  change Program.bind (ordinaryObjectCreate none) (fun o => writePairs o (keys.zip values)) = _
  congr 1; funext o; exact writes o same

theorem finish_array (r : Realm) (values : List Value) :
    finishResults r none values =
      Program.bind (createArrayFromList r values) (fun o => Program.done (.object o)) := rfl

theorem output_properties (valid : Valid z)
    (run : Runs δ h (Zip.step r z) final (.ok (some (v,next)))) (keyed : z.keys = some keys) :
    ∃ before values, keys.length = values.length ∧
      Runs δ before (Program.bind (ordinaryObjectCreate none) (fun o => writeKeys o keys values))
        final (.ok v) := by
  obtain ⟨before,values,count,done⟩ := (preserves valid run).finish
  have same := (valid.keys keys keyed).trans count.symm
  rw [keyed,finish_keyed r same] at done
  exact ⟨_,_,same,done⟩

/-- The helper has not run its closure when allocated. Source origin
is captured only after all acquisition effects have completed. -/
def created (r : Realm) (h : Heap) (z : ZipState) : Cell :=
  {base := Ordinary.create (some r.iteratorHelperProto),
   helper := some ⟨r,h.contexts.head?.bind (·.origin),.suspendedStart (.zip z)⟩}

private def Contexts : {α : Type} → Command α → Heap → Heap → Outcome α → Prop
  | _, .contexts, h,final,result => final = h ∧ result = .ok h.contexts
  | _,_,_,_,_ => True

private theorem contexts {cmd : Command α} {result : Outcome α}
    (step : Executes δ h cmd final result) : Contexts cmd h final result := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

private theorem create_iff :
    Runs δ h (createIteratorHelper r (.zip z)) final out ↔
      ∃ o, h.objects o = none ∧ final = h.set o (created r h z) ∧ out = .ok (.object o) := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨ctx,result⟩ := contexts cmd
      cases ctx; cases result
      · change Runs δ h (Program.bind (alloc (created r h z))
          (fun o => Program.done (.object o))) final out at tail
        have alloc_iff {mid : Heap} {ans : Outcome ObjectId} :
            Runs δ h (alloc (created r h z)) mid ans ↔
              ∃ o, h.objects o = none ∧ mid = h.set o (created r h z) ∧ ans = .ok o := by
          change ReferenceRecords.run δ _ h mid ans ↔ _
          rw [ReferenceRecords.run_alloc]; rfl
        rcases Conventions.question_iff.mp tail with ⟨_,o,get,done⟩|⟨_,bad,_⟩
        · obtain ⟨_,fresh,rfl,eq⟩ := alloc_iff.mp get
          cases eq; cases done; exact ⟨_,fresh,rfl,rfl⟩
        · obtain ⟨_,_,_,bad⟩ := alloc_iff.mp bad
          contradiction
  · rintro ⟨o,fresh,rfl,rfl⟩
    exact .step .contexts (.step (.alloc fresh) .done)

theorem start_iff (keyed : Bool) (input raw : Value) :
    Runs δ h (Zip.start r keyed input raw) final out ↔
    (∃ mid state obj, Runs δ h (prepare r keyed input raw) mid (.ok state) ∧
      Valid state ∧ state.keys.isSome = keyed ∧ none ∉ state.slots ∧
      mid.objects obj = none ∧ final = mid.set obj (created r mid state) ∧
      out = .ok (.object obj)) ∨
    (∃ err, Runs δ h (prepare r keyed input raw) final (.error err) ∧ out = .error err) := by
  rw [start,Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨mid,state,pre,done⟩
    obtain ⟨o,fresh,after,answer⟩ := create_iff.mp done
    obtain ⟨valid,kind,all⟩ := prepare_valid pre
    exact ⟨mid,state,o,pre,valid,kind,all,fresh,after,answer⟩
  · rintro ⟨mid,state,o,pre,_,_,_,fresh,after,answer⟩
    exact ⟨mid,state,pre,create_iff.mpr ⟨o,fresh,after,answer⟩⟩

end Ecma262.Runtime.ZipAudit

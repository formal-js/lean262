module

public import Ecma262.Runtime.IteratorResumeAudit.Return

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorResumeAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {r initial : Realm} {h m f : Heap} {δ : Dispatch} {obj fn id : ObjectId}
  {c : Cell} {sl : HelperSlots} {state : HelperState} {status : HelperStatus}
  {closing : Bool} {recv v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy
open Enumeration (ResultMethods publish)
open CollectionAbrupt (Published)

def exit (h m : Heap) (obj : ObjectId) (latest : Cell) (sl : HelperSlots) (status : HelperStatus) :=
  set {m with contexts := h.contexts} obj latest sl status

/-- All finite outcomes of advancing a suspended helper. A yield
allocates in the closure realm, exhaustion in the method realm, and
an internal failure acquires its identity inside the closure frame. -/
inductive Next (δ : Dispatch) (r : Realm) (h : Heap) (obj : ObjectId)
    (c : Cell) (sl : HelperSlots) (state : HelperState) : Heap → Outcome Value → Prop
  | failed {m : Heap} (step : advance δ sl.realm state (running h obj c sl) m (.error raw))
      (thrown : Published sl.realm m raw after err)
      (current : after.objects obj = some latest) :
      Next δ r h obj c sl state (exit h after obj latest sl .completed) (.error err)
  | exhausted {m : Heap} {id : ObjectId} (step : advance δ sl.realm state (running h obj c sl) m (.ok none))
      (current : m.objects obj = some latest)
      (fresh : (exit h m obj latest sl .completed).objects id = none) :
      Next δ r h obj c sl state (publish r (exit h m obj latest sl .completed) id .undefined true)
        (.ok (.object id))
  | suspended {m : Heap} {id : ObjectId} (step : advance δ sl.realm state (running h obj c sl) m (.ok (some (x,next))))
      (fresh : m.objects id = none)
      (current : (publish sl.realm m id x false).objects obj = some latest) :
      Next δ r h obj c sl state
        (exit h (publish sl.realm m id x false) obj latest sl (.suspendedYield next))
        (.ok (.object id))

theorem next_resume (live : h.objects obj = some c) :
    resume δ r obj sl state false h f out ↔ Next δ r h obj c sl state f out := by
  rw [resume_at live]
  constructor
  · rintro ⟨mid,reply,work,last⟩
    rcases reply with e|(_|⟨id,next⟩)
    · obtain ⟨_,found,rfl,rfl⟩ := finish_iff.mp last
      obtain ⟨_,_,step,thrown⟩ := work
      rcases followed_error.mp step with bad|⟨_,a,_,tail⟩
      · exact .failed bad thrown found
      rcases a with _|⟨_,_⟩ <;> simp [emit,followed,result,success] at tail
    · obtain ⟨_,found,id,free,rfl,rfl⟩ := finish_iff.mp last
      obtain ⟨_,a,step,last⟩ := followed_ok.mp work
      rcases a with _|⟨_,_⟩
      · obtain ⟨rfl,_⟩ := last
        exact .exhausted step found free
      simp [emit,followed,success] at last
    · obtain ⟨_,found,rfl,rfl⟩ := finish_iff.mp last
      obtain ⟨_,a,step,emitResult⟩ := followed_ok.mp work
      rcases a with _|⟨x,next'⟩
      · cases emitResult.2
      obtain ⟨_,_,⟨_,free,rfl,eq⟩,rfl,done⟩ := followed_ok.mp emitResult
      cases eq
      cases done
      exact .suspended step free found
  · intro path
    cases path with
    | failed step thrown current =>
      exact ⟨_,.error _,⟨_,_,.inr ⟨_,step,rfl⟩,thrown⟩,_,current,rfl,rfl⟩
    | exhausted step current fresh =>
      exact ⟨_,.ok none,.inl ⟨_,_,step,rfl,rfl⟩,_,current,done_iff.mpr ⟨_,fresh,rfl,rfl⟩⟩
    | suspended step fresh current =>
      exact ⟨_,.ok (some _),.inl ⟨_,_,step,.inl ⟨_,_,⟨_,fresh,rfl,rfl⟩,rfl,rfl⟩⟩,
        _,current,rfl,rfl⟩

theorem next_iff (basic : ResultMethods δ) (live : h.objects obj = some c)
    (present : c.helper = some sl)
    (ready : sl.status = .suspendedStart state ∨ sl.status = .suspendedYield state) :
    Runs δ h (iteratorHelper r (.object obj) false) f out ↔ Next δ r h obj c sl state f out := by
  rw [method_at basic live present]
  rcases ready with tag|tag <;> rw [action,tag] <;> exact next_resume live


private theorem mapped {p : Program α} (k : α → β) :
    followed (run δ p) (fun x => success (k x)) h f out ↔
      ∃ answer, Runs δ h p f answer ∧ out = Except.map k answer := by
  constructor
  · rintro (⟨_,x,step,rfl,rfl⟩|⟨_,step,rfl⟩)
    · exact ⟨_,step,rfl⟩
    · exact ⟨_,step,rfl⟩
  · rintro ⟨e|x,step,rfl⟩
    · exact .inr ⟨_,step,rfl⟩
    · exact .inl ⟨_,_,step,rfl,rfl⟩

theorem lazy_iff {s : LazyState} :
    advance δ r (.lazy s) h f out ↔
      ∃ a, Runs δ h (lazyStep r s) f a ∧
        out = Except.map (fun ans => ans.map fun (v,t) => (v,.lazy t)) a := mapped _

theorem zip_iff {z : ZipState} :
    advance δ r (.zip z) h f out ↔
      ∃ a, Runs δ h (Zip.step r z) f a ∧
        out = Except.map (fun ans => ans.map fun (v,t) => (v,.zip t)) a := mapped _

theorem next_status (path : Next δ r h obj c sl state f out) :
    f.contexts = h.contexts ∧
    ∃ latest kind, f.objects obj = some (record latest sl kind) ∧
      (kind = .completed ∨ ∃ next, kind = .suspendedYield next) := by
  cases path with
  | failed => exact ⟨rfl,_,_,Heap.get_set ..,.inl rfl⟩
  | suspended => exact ⟨rfl,_,_,Heap.get_set ..,.inr ⟨_,rfl⟩⟩
  | exhausted step current fresh =>
    rename_i latest m id
    have ne : obj ≠ id := by
      rintro rfl
      rw [exit,set,Heap.get_set] at fresh
      contradiction
    refine ⟨rfl,latest,.completed,?_,.inl rfl⟩
    simp only [publish,Heap.get_other _ _ _ _ ne]
    exact Heap.get_set ..


end Ecma262.Runtime.IteratorResumeAudit

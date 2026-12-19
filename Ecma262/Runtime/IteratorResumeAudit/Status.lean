module

public import Ecma262.Runtime.IteratorResumeAudit.Methods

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
open WeakConstructors (enter)
open PromiseAudit (Code)

def running (h : Heap) (obj : ObjectId) (c : Cell) (sl : HelperSlots) :=
  entered (set h obj c sl .executing) obj sl

/-- The generator component points to a synchronous Iterator Helper.
The saved script origin and realm, including a foreign realm, are
restored above the caller. No Function object owns that closure frame. -/
theorem running_sync (plain : c.generatorSlots = none)
    (unmarked : c.undefinedSlots.contains "AsyncGeneratorState" = false) :
    let w := running h obj c sl
    w.generatorKind = some false ∧
    w.contexts = {realm := sl.realm, generator := some obj, origin := sl.origin} :: h.contexts ∧
    w.objects obj = some (record c sl .executing) ∧
    (record c sl .executing).hasInternalSlot .GeneratorState = true ∧
    (record c sl .executing).hasInternalSlot .GeneratorBrand = true ∧
    (record c sl .executing).hasInternalSlot .UnderlyingIterators = true := by
  intro w
  have live : w.objects obj = some (record c sl .executing) := Heap.get_set ..
  refine ⟨?_,rfl,live,by simp [Cell.hasInternalSlot,Cell.typedSlot,record],by
    simp [Cell.hasInternalSlot,Cell.typedSlot,record],rfl⟩
  have top : w.contexts.head? = some (helperContext obj sl) := rfl
  simp at unmarked
  simp [Heap.generatorKind,top,helperContext,live,record,plain,unmarked]

theorem done_iff :
    done r h f out ↔ ∃ id, h.objects id = none ∧
      f = publish r h id .undefined true ∧ out = .ok (.object id) := by
  unfold done followed result success
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      exact ⟨_,free,rfl,rfl⟩
    · contradiction
  · rintro ⟨id,free,rfl,rfl⟩
    exact .inl ⟨_,id,⟨id,free,rfl,rfl⟩,rfl,rfl⟩

/-- The heap restored after the closure is not the original heap.
Only the caller's stack is restored. The final transition consults
the object *after* all callbacks and error allocations have run. -/
theorem resume_at (live : h.objects obj = some c) :
    resume δ r obj sl state closing h f out ↔
      ∃ mid reply, localOutcome sl.realm (closure δ sl.realm state closing)
        (running h obj c sl) mid reply ∧
      finish r obj sl reply {mid with contexts := h.contexts} f out := by
  rw [resume,assign_at live,ArgumentAudit.inspect]
  constructor
  · rintro ⟨_,reply,⟨mid,work,rfl⟩,last⟩
    exact ⟨mid,reply,work,last⟩
  · rintro ⟨mid,reply,work,last⟩
    exact ⟨_,reply,⟨mid,work,rfl⟩,last⟩

def resulting : Outcome Reply → HelperStatus
  | .ok (some (_,next)) => .suspendedYield next
  | _ => .completed

def returned (r : Realm) (h f : Heap) (out : Outcome Value) : Outcome Reply → Prop
  | .error err => f = h ∧ out = .error err
  | .ok none => ∃ id, h.objects id = none ∧ f = publish r h id .undefined true ∧ out = .ok (.object id)
  | .ok (some (id,_)) => f = h ∧ out = .ok (.object id)

theorem finish_iff :
    finish r obj sl reply h f out ↔ ∃ c, h.objects obj = some c ∧
      returned r (set h obj c sl (resulting reply)) f out reply := by
  rcases reply with _|(_|⟨_,_⟩) <;> simp only [finish,returned,resulting,assign,done_iff,success]

private theorem other (ne : obj ≠ id) :
    (publish r h id v doneFlag).objects obj = h.objects obj := by
  simp only [publish,Heap.get_other _ _ _ _ ne]

theorem finish_state (last : finish r obj sl reply h f out) :
    f.contexts = h.contexts ∧
    ∃ latest, h.objects obj = some latest ∧ f.objects obj = some (record latest sl (resulting reply)) := by
  obtain ⟨latest,live,path⟩ := finish_iff.mp last
  rcases reply with _|(_|⟨_,_⟩)
  · obtain ⟨rfl,_⟩ := path
    exact ⟨rfl,_,live,Heap.get_set ..⟩
  · obtain ⟨id,free,rfl,_⟩ := path
    have ne : obj ≠ id := by
      rintro rfl
      rw [set,Heap.get_set] at free
      contradiction
    exact ⟨rfl,_,live,(other ne).trans (Heap.get_set ..)⟩
  · obtain ⟨rfl,_⟩ := path
    exact ⟨rfl,_,live,Heap.get_set ..⟩

theorem resume_state (live : h.objects obj = some c) (ran : resume δ r obj sl state closing h f out) :
    f.contexts = h.contexts ∧
    ∃ mid reply latest, localOutcome sl.realm (closure δ sl.realm state closing)
        (running h obj c sl) mid reply ∧ mid.objects obj = some latest ∧
        f.objects obj = some (record latest sl (resulting reply)) ∧
        (closing = true → resulting reply = .completed) := by
  obtain ⟨mid,reply,work,last⟩ := (resume_at live).mp ran
  obtain ⟨stack,latest,found,saved⟩ := finish_state last
  refine ⟨stack,mid,reply,latest,work,found,saved,?_⟩
  rintro rfl
  rcases reply with _|(_|⟨id,next⟩)
  · rfl
  · rfl
  · change clean _ _ _ _ _ _ _ at work
    cases clean_ok work


end Ecma262.Runtime.IteratorResumeAudit

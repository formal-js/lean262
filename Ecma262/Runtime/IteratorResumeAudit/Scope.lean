module

public import Ecma262.Runtime.IteratorResumeAudit.Cleanup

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
open ArgumentAudit (inspect run_inspect)

def record (c : Cell) (sl : HelperSlots) (status : HelperStatus) :=
  {c with helper := some {sl with status}}

def set (h : Heap) (obj : ObjectId) (c : Cell) (sl : HelperSlots) (status : HelperStatus) :=
  h.set obj (record c sl status)

/-- Consult the latest object, retaining own properties changed by
getters and calls. The next computation starts on the updated heap. -/
def assign (obj : ObjectId) (sl : HelperSlots) (status : HelperStatus)
    (next : Effect α) : Effect α := fun h f out =>
  ∃ c, h.objects obj = some c ∧ next (set h obj c sl status) f out

theorem assign_at {next : Effect α} (live : h.objects obj = some c) :
    assign obj sl status next h f out ↔ next (set h obj c sl status) f out := by
  simp [assign,live]

theorem assign_run {k : Unit → Program α} :
    run δ (Program.bind (setHelperState obj sl status) k) =
      assign obj sl status (run δ (k ())) := by
  simp only [setHelperState,Bind.bind,run_bind,run_read,run_write]
  funext h f out
  apply propext
  simp only [followed,objectSlot,writeSlot,assign,reduceCtorEq,and_false,exists_false,
    false_and,or_false]
  constructor
  · rintro ⟨_,_,⟨_,_,⟨_,live,rfl,eq⟩,⟨_,rfl,_⟩⟩,step⟩
    cases eq
    exact ⟨_,live,step⟩
  · rintro ⟨_,live,step⟩
    exact ⟨_,(),⟨_,_,⟨_,live,rfl,rfl⟩,⟨⟨_,live⟩,rfl,trivial⟩⟩,step⟩

def entered (h : Heap) (obj : ObjectId) (sl : HelperSlots) :=
  {h with contexts := helperContext obj sl :: h.contexts}

def localOutcome (r : Realm) (work : Effect α) : Effect α :=
  fun h f out => match out with
  | .ok x => work h f (.ok x)
  | .error e => ∃ m raw, work h m (.error raw) ∧ CollectionAbrupt.Published r m raw f e

/-- The helper's saved realm and script origin are active for the
closure, including any conversion of an internal fault to a throw.
The method frame is restored on both normal and abrupt paths. -/
def withFrame (obj : ObjectId) (sl : HelperSlots) (work : Effect α) : Effect α := fun h f out =>
  ∃ m, localOutcome sl.realm work (entered h obj sl) m out ∧ f = {m with contexts := h.contexts}

theorem run_withFrame (p : Program α) :
    run δ (withContext (helperContext obj sl) (exposeThrow sl.realm p)) =
      withFrame obj sl (run δ p) := by
  funext h f out
  apply propext
  change Runs _ _ _ _ _ ↔ _
  rw [GlobalAudit.restored]
  cases out <;> simp only [withFrame,entered,localOutcome,run,CollectionAbrupt.expose_error,
    BufferConstructors.exposed_ok]

def done (r : Realm) : Effect Value :=
  followed (result r .undefined true) (fun id => success (.object id))

def finish (r : Realm) (obj : ObjectId) (sl : HelperSlots) : Outcome Reply → Effect Value
  | .error err => assign obj sl .completed (fun h f out => f = h ∧ out = .error err)
  | .ok none => assign obj sl .completed (done r)
  | .ok (some (id,next)) => assign obj sl (.suspendedYield next) (success (.object id))

def resume (δ : Dispatch) (r : Realm) (obj : ObjectId) (sl : HelperSlots)
    (state : HelperState) (closing : Bool) :=
  assign obj sl .executing
    (inspect (withFrame obj sl (closure δ sl.realm state closing)) (finish r obj sl))

theorem run_resume (basic : ResultMethods δ) :
    run δ (resumeHelper r obj sl state closing) = resume δ r obj sl state closing := by
  simp only [resumeHelper,Bind.bind,assign_run,run_inspect,run_withFrame,run_closure basic,resume]
  apply congrArg (assign _ _ _)
  apply congrArg (inspect _)
  funext answer
  rcases answer with err|(_|⟨id,next⟩)
  · simp only [finish,assign_run]
    apply congrArg (assign _ _ _)
    funext h f out
    exact propext EnvironmentRecords.finish_iff
  · simp only [finish,assign_run,run_done_result basic,done]
  · simp only [finish,assign_run,pure,run_done]


end Ecma262.Runtime.IteratorResumeAudit

module

public import Ecma262.Runtime.IteratorResumeAudit.Scope
public import Ecma262.Runtime.IteratorTransformAudit.Creation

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
open IteratorConstructors (Linked Installed)
open WeakConstructors (Entry enter)

def action (δ : Dispatch) (r : Realm) (obj : ObjectId) (sl : HelperSlots)
    (closing : Bool) : Effect Value :=
  match sl.status with
  | .executing => ReferenceRecords.failure .typeError
  | .completed => done r
  | .suspendedStart state =>
    if closing then
      assign obj sl .completed (followed (clean δ r state ()) fun _ => done r)
    else resume δ r obj sl state false
  | .suspendedYield state => resume δ r obj sl state closing

def helper (δ : Dispatch) (r : Realm) (recv : Value) (closing : Bool) : Effect Value :=
  followed (ArgumentAudit.expectObject recv) fun obj =>
  followed (objectSlot obj) fun c =>
    match c.helper with
    | none => ReferenceRecords.failure .typeError
    | some sl => action δ r obj sl closing

theorem run_helper (basic : ResultMethods δ) (recv : Value) (closing : Bool) :
    run δ (iteratorHelper r recv closing) = helper δ r recv closing := by
  simp only [iteratorHelper,Bind.bind,run_bind,ArgumentAudit.run_object_required,run_read,helper]
  apply congrArg (followed _)
  funext obj
  apply congrArg (followed _)
  funext c
  cases c.helper with
  | none => exact run_raise _
  | some sl =>
    unfold action
    cases st : sl.status <;> cases closing <;> simp only [st] <;>
      first | exact run_resume basic | exact run_raise _ | exact run_done_result basic | skip
    simp only [ite_true,assign_run]
    simp only [run_bind,run_clean,done,run_done_result basic]

theorem helper_at (live : h.objects obj = some c) (present : c.helper = some sl) :
    helper δ r (.object obj) closing h f out ↔ action δ r obj sl closing h f out := by
  simp only [helper,ArgumentAudit.expectObject,followed_success]
  simp only [followed,objectSlot,live,
    Option.some.injEq,reduceCtorEq,and_false,false_and,exists_false,or_false]
  constructor
  · rintro ⟨_,_,⟨_,rfl,rfl,eq⟩,tail⟩
    cases eq
    rwa [present] at tail
  · intro tail
    exact ⟨_,_,⟨c,rfl,rfl,rfl⟩,by rwa [present]⟩

theorem method_at (basic : ResultMethods δ) (live : h.objects obj = some c)
    (present : c.helper = some sl) :
    Runs δ h (iteratorHelper r (.object obj) closing) f out ↔
      action δ r obj sl closing h f out := by
  change run _ _ _ _ _ ↔ _
  rw [run_helper basic,helper_at live present]

def builtin (closing : Bool) : Builtin := if closing then .helperReturn else .helperNext

def label (closing : Bool) := if closing then lit "return" else lit "next"

/-- No argument supplied to either method is forwarded to the closure.
Method and receiver can originate in different realms. -/
theorem invoke (code : PromiseAudit.Code r h fn (builtin closing)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (helper dispatch r recv closing) h f out := by
  apply PromiseHandlers.invoke_code code
  cases closing <;> exact run_helper (fun _ _ _ _ _ => rfl) _ _

theorem entry (live : Entry r h fn (builtin closing) (label closing) 0 false) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (helper dispatch r recv closing) h f out :=
  invoke (by obtain ⟨_,found,owner,kind,yes,_⟩ := live.live; exact ⟨_,found,kind,owner,yes⟩)

theorem installed {method : IteratorConstructors.Method} (live : Installed r h)
    (link : Linked r h method fn)
    (tag : method.code = if closing then .helperReturn else .helperNext) :
    Runs dispatch h (IteratorTransformAudit.publicCall r method recv args) f out ↔
      ArrayPublic.observe r fn (helper dispatch r recv closing) h f out := by
  apply IteratorTransformAudit.observed live link
  rw [tag]
  cases closing <;> exact run_helper (fun _ _ _ _ _ => rfl) _ _


end Ecma262.Runtime.IteratorResumeAudit

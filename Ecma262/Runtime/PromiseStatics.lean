module

public import Ecma262.Runtime.PromiseStatics.Intrinsic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords
open PromiseAudit (Record)
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {ctor obj : ObjectId}
    {c : Cell} {recv fn : Value} {args : List Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An object receiver need not even be a constructor on the identity
path. Both the callback and the subsequent property lookup may mutate
the heap. The builtin restores the caller's execution contexts. -/
theorem public_try_identity (ins : Record r h) (id : ObjectId) (link : Link r h .tryCall id)
    (callbackRun : Runs dispatch (enter h r id) (call fn .undefined args) mid (.ok (.object obj)))
    (live : mid.objects obj = some c) (brand : c.hasPromiseState = true)
    (read : constructor dispatch obj mid final (.ok (.object ctor))) :
    Runs dispatch h (publicCall r .tryCall (.object ctor) (fn :: args))
      {final with contexts := h.contexts} (.ok (.object obj)) := by
  rw [observed ins link,← run_method]
  exact ⟨_,try_identity callbackRun live brand read,rfl⟩

theorem public_identity (ins : Record r h) (id : ObjectId) (link : Link r h .resolve id)
    (live : h.objects obj = some c) (brand : c.hasPromiseState = true)
    (read : constructor dispatch obj (enter h r id) final (.ok (.object ctor))) :
    Runs dispatch h (publicCall r .resolve (.object ctor) (.object obj :: args))
      {final with contexts := h.contexts} (.ok (.object obj)) := by
  rw [observed ins link,← run_method]
  exact ⟨_,identity live brand read,rfl⟩

/-- An exception from the constructor getter on the callback's normal
result is propagated. It is not handled as a throw from the callback. -/
theorem getter_throw (ins : Record r h) (id : ObjectId) (link : Link r h .tryCall id)
    (callbackRun : Runs dispatch (enter h r id) (call fn .undefined args) mid (.ok (.object obj)))
    (live : mid.objects obj = some c) (brand : c.hasPromiseState = true)
    (read : constructor dispatch obj mid final (.error (.thrown eVal))) :
    Runs dispatch h (publicCall r .tryCall (.object ctor) (fn :: args))
      {final with contexts := h.contexts} (.error (.thrown eVal)) := by
  rw [observed ins link]
  refine ⟨final,final,.thrown eVal,?_,⟨rfl,rfl⟩,rfl⟩
  change attempt dispatch r (.object ctor) fn args _ _ _
  refine ⟨mid,.ok (.object obj),?_,?_⟩
  · rw [← run_call]; exact callbackRun
  · exact .inr ⟨_,⟨_,live,by rw [ite_eq_left brand]; exact .inl ⟨_,read,rfl⟩⟩,rfl⟩

theorem public_resolvers (ins : Record r h) (id : ObjectId) (link : Link r h .withResolvers id)
    (ready : Supplied dispatch r recv (enter h r id) mid cap)
    (free : mid.objects obj = none) :
    Runs dispatch h (publicCall r .withResolvers recv args)
      {result r mid obj cap with contexts := h.contexts} (.ok (.object obj)) := by
  rw [observed ins link]
  exact ⟨_,.inr ⟨_,_,_,ready,free,rfl,rfl⟩,rfl⟩

/-- The fresh result container cannot coincide with either callable.
The constructor may deliberately choose the same callback twice. -/
theorem separate {δ : Dispatch} {cap : PromiseCapability}
    (made : Supplied δ r recv h mid cap) (free : mid.objects obj = none) :
    obj ≠ cap.resolve ∧ obj ≠ cap.reject := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,left,_⟩,⟨_,right,_⟩⟩ := made
  constructor
  · rintro rfl; rw [left] at free; contradiction
  · rintro rfl; rw [right] at free; contradiction

private theorem preserved {cap : PromiseCapability} {fn : ObjectId} {code : Builtin}
    {label : JSString} {arity : Nat} {enabled : Bool} {stack : ContextStack}
    (live : PromiseAudit.Entry r mid fn code label arity enabled)
    (free : mid.objects obj = none) :
    PromiseAudit.Entry r {result r mid obj cap with contexts := stack} fn code label arity enabled := by
  obtain ⟨_,found,props⟩ := live.live
  have ne : fn ≠ obj := fun eq => by rw [eq,free] at found; contradiction
  exact ⟨_,(untouched (r := r) (cap := cap) (h := mid) ne).trans found,props⟩

/-- Writing the three public properties does not consume or replace the
shared resolving record, and the actual closures still point at that
record after restoring the caller's stack. -/
theorem generated_after {executor promise yes no : ObjectId} {pair once : RecordId}
    (generated : PromiseAudit.Generated r mid executor promise yes no pair once)
    (free : mid.objects obj = none) (stack : ContextStack) :
    PromiseAudit.Generated r {result r mid obj ⟨promise,yes,no⟩ with contexts := stack}
      executor promise yes no pair once := by
  have ne : promise ≠ obj := by
    rintro rfl
    have live := generated.pending
    rw [free] at live; contradiction
  exact ⟨(untouched (r := r) (h := mid) (cap := ⟨promise,yes,no⟩) ne).trans generated.pending,
    preserved generated.executorCode free,preserved generated.resolveCode free,
    preserved generated.rejectCode free,generated.resolvingFuncs,generated.promiseOrEmpty⟩

end Ecma262.Runtime.PromiseStatics

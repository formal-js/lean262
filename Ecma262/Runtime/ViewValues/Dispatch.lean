module

public import Ecma262.Runtime.ViewValues.Effects
public import Ecma262.Runtime.ViewConstructors
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ProxyAudit.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ViewValues
open StandardObjects ReferenceRecords
open WeakConstructors (Entry wrap enter)
open ViewConstructors (arity Installed Intact filled)
open BufferConstructors (memberProperty)
open CollectionAbrupt (expose_error)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {h mid final : Heap} {base o fn : ObjectId} {c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {op : DataViewMethod} {v : DataViewSlots}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Read the property with an explicit receiver. Scalar methods are called
with the supplied arguments. Accessors are invoked by [[Get]] itself. -/
def access (base : ObjectId) (op : DataViewMethod) (recv : Value) (args : List Value) :
    Program Value :=
  let read := invoke base (.get (.str op.name) recv)
  if (arity op).isSome then Program.bind read fun f => call f recv args else read

def Link (r : Realm) (h : Heap) (op : DataViewMethod) (fn : ObjectId) : Prop :=
  own h r.dataViewProto (.str op.name) = some (memberProperty (arity op) fn) ∧
    ∃ label, Entry r h fn (.dataView op) label ((arity op).getD 0) false

theorem dispatch_call (link : Link r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    ArrayPublic.observe r fn (method dispatch r op recv args) h final out := by
  obtain ⟨_,_,entry⟩ := link
  rw [ViewConstructors.method_iff entry,wrap,GlobalAudit.restored,← run_method]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem link_after (ins : Installed r h) (frame : Intact r h mid) (op : DataViewMethod) :
    ∃ fn, Link r mid op fn := by
  obtain ⟨fn,label,desc,entry⟩ := ins.member frame op
  exact ⟨fn,by simpa only [own,frame.proto] using desc,_,entry⟩

private theorem without_args (getter : arity op = none) (r : Realm) (args : List Value) :
    method dispatch r op recv [] = method dispatch r op recv args := by
  cases op with
  | get k | set k => cases k <;> contradiction
  | _ => rfl

/-- The prototype may be read directly, or reached by delegating an
ordinary instance read with the original receiver. -/
theorem observed (ins : Installed r h) (frame : Intact r h mid)
    (link : Link r mid op fn)
    (route : ∀ last result, Runs dispatch mid (invoke base (.get (.str op.name) recv)) last result ↔
      Runs dispatch mid (invoke r.dataViewProto (.get (.str op.name) recv)) last result) :
    Runs dispatch mid (access base op recv args) final out ↔
      ArrayPublic.observe r fn (method dispatch r op recv args) mid final out := by
  obtain ⟨pc,found,flavor,plain,_⟩ := ins.ordinary
  have live := frame.proto.trans found
  have prop := link.1
  simp only [own,live,Option.bind_some] at prop
  let key := Key.str op.name
  have seen : Exact dispatch mid (invoke r.dataViewProto (.own key)) mid
      (some (memberProperty (arity op) fn)) := by
    intro last result
    rw [StringInstances.invoke_iff live (p := .done (some (memberProperty (arity op) fn))) (by
      simp [key,ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,prop])]
    exact ArrayInstances.done_iff
  have get : ∀ last result, Runs dispatch mid (invoke base (.get key recv)) last result ↔
      Runs dispatch mid (if (arity op).isSome then .done (.object fn)
        else call (.object fn) recv []) last result := by
    intro last result
    rw [route,StringInstances.invoke_iff live (p := ordinaryGet r.dataViewProto key recv)
      (by simp [key,ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind seen]
    cases arity op <;> rfl
  unfold access
  cases ar : arity op with
  | none =>
    rw [← without_args (recv := recv) ar]
    simpa only [ar,Bool.false_eq_true,Option.isSome_none,ite_false] using
      (get final out).trans (by rw [ar]; exact dispatch_call (args := []) (recv := recv) link)
  | some n =>
    have head : Exact dispatch mid (invoke base (.get key recv)) mid (.object fn) := by
      intro last result
      rw [get,ar]
      exact ArrayInstances.done_iff
    simp only [Option.isSome_some,ite_true]
    rw [ProxyAudit.exact_bind head]
    exact dispatch_call link

/-- Every one of the 25 installed entries, including borrowed methods and
getters with arbitrary receiver. -/
theorem installed (ins : Installed r h) (op : DataViewMethod) :
    ∃ fn, Link r h op fn ∧ ∀ recv args final out,
      Runs dispatch h (access r.dataViewProto op recv args) final out ↔
        ArrayPublic.observe r fn (method dispatch r op recv args) h final out := by
  obtain ⟨fn,link⟩ := link_after ins (.refl r h) op
  exact ⟨fn,link,fun _ _ _ _ => observed ins (.refl r h) link fun _ _ => Iff.rfl⟩

theorem inherited (ins : Installed r h) (frame : Intact r h mid)
    (live : mid.objects o = some (filled r.dataViewProto v)) (op : DataViewMethod) :
    ∃ fn, Link r mid op fn ∧ ∀ args final out,
      Runs dispatch mid (access o op (.object o) args) final out ↔
        ArrayPublic.observe r fn (method dispatch r op (.object o) args) mid final out := by
  obtain ⟨fn,link⟩ := link_after ins frame op
  refine ⟨fn,link,fun _ _ _ => observed ins frame link ?_⟩
  intro last result
  have no : Exact dispatch mid (invoke o (.own (.str op.name))) mid none := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done none) rfl]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch mid (invoke o .getProto) mid (some r.dataViewProto) := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done (some r.dataViewProto)) rfl]
    exact ArrayInstances.done_iff
  rw [StringInstances.invoke_iff live (p := ordinaryGet o (.str op.name) (.object o)) rfl]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind no,ProxyAudit.exact_bind proto]

end Ecma262.Runtime.ViewValues

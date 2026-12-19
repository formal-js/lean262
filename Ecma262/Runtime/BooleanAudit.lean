module

public import Ecma262.Runtime.BooleanAudit.Constructor
public import Ecma262.Runtime.BooleanAudit.Proxy

@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o p fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {b : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {op : Op}
open FundamentalConstructors (booleanHeap)

/-- A method search on an empty fresh wrapper follows [[Prototype]].
The original receiver, which can be a primitive, is retained in [[Get]]. -/
theorem inherited_lookup (ins : Installed r h) (link : Link r h op fn)
    (live : h.objects o = some (Instances.wrapper r.booleanProto (.boolean b))) :
    TemplateAudit.Exact dispatch h (invoke o (.get (.str op.name) recv)) h (.object fn) := by
  obtain ⟨c,found,ord,typed,_⟩ := ins.prototype
  have ownFn := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at ownFn
  have fromProto : TemplateAudit.Exact dispatch h
      (invoke r.booleanProto (.get (.str op.name) recv)) h (.object fn) := by
    apply ProxyAudit.exact_data found _ ownFn
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,ord,typed,ordinaryBody]
  intro last out
  rw [StringInstances.invoke_iff live (p := ordinaryGet o (.str op.name) recv) rfl]
  have missing : TemplateAudit.Exact dispatch h (invoke o (.own (.str op.name))) h none := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done none) rfl]
    exact ArrayInstances.done_iff
  have proto : TemplateAudit.Exact dispatch h (invoke o .getProto) h (some r.booleanProto) := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done (some r.booleanProto)) rfl]
    exact ArrayInstances.done_iff
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind missing,ProxyAudit.exact_bind proto]
  exact fromProto _ _

theorem invoke_box (ins : Installed r h) (live :
    h.objects o = some (Instances.wrapper r.booleanProto (.boolean b))) :
    TemplateAudit.Exact dispatch h (invokeValue r (.object o) (.str op.name) args) h
      (op.result b) := by
  obtain ⟨fn,link⟩ := ins.methods op
  intro last out
  change Runs _ _ (Program.bind (invoke o (.get (.str op.name) (.object o)))
    fun v => call v (.object o) args) _ _ ↔ _
  rw [ProxyAudit.exact_bind (inherited_lookup ins link live),borrowed_iff link.2.1,observed,
    object live]
  rfl

/-- Invoking the method on a Boolean primitive allocates a temporary box
only for GetV. Its primitive receiver is passed unmodified to Call. -/
theorem invoke_primitive (ins : Installed r h) :
    Runs dispatch h (invokeValue r (.boolean b) (.str op.name) args) final out ↔
    ∃ id, h.objects id = none ∧
      final = h.set id (Instances.wrapper r.booleanProto (.boolean b)) ∧
      out = .ok (op.result b) := by
  let cell := Instances.wrapper r.booleanProto (.boolean b)
  have rest {id : ObjectId} (free : h.objects id = none) :
      Runs dispatch (h.set id cell)
        (Program.bind (invoke id (.get (.str op.name) (.boolean b))) fun f =>
          call f (.boolean b) args) final out ↔
      final = h.set id cell ∧ out = .ok (op.result b) := by
    have ins' : Installed r (h.set id cell) := by
      apply ins.preserved
      intro j c old
      have ne : j ≠ id := by rintro rfl; rw [old] at free; contradiction
      exact (Heap.get_other _ _ _ _ ne).trans old
    obtain ⟨fn,link⟩ := ins'.methods op
    rw [ProxyAudit.exact_bind (inherited_lookup ins' link (Heap.get_set _ _ cell)),
      borrowed_iff link.2.1]
    rfl
  simp only [invokeValue,getV,Bind.bind,Program.bind_assoc]
  rw [Conventions.question_iff]
  have box {after result} :
      Runs dispatch h (toObject r (.boolean b)) after result ↔
      ∃ id, h.objects id = none ∧ after = h.set id cell ∧ result = .ok id := by
    change ReferenceRecords.run _ (alloc cell) _ _ _ ↔ _
    rw [ReferenceRecords.run_alloc]
    rfl
  constructor
  · rintro (⟨_,id,made,use⟩|⟨_,made,_⟩)
    · obtain ⟨_,free,rfl,eq⟩ := box.mp made
      cases eq
      exact ⟨id,free,(rest free).mp use⟩
    · obtain ⟨_,_,_,bad⟩ := box.mp made
      contradiction
  · rintro ⟨id,free,answer⟩
    exact .inl ⟨_,id,box.mpr ⟨id,free,rfl,rfl⟩,(rest free).mpr answer⟩

theorem new_then_invoke (ins : Installed r h) (free : h.objects o = none) (op : Op)
    (args extra : List Value) :
    let b := (argument args 0).toBoolean r.options.web
    let after := booleanHeap h o r.booleanProto b
    Runs dispatch h (construct r.booleanConstructor args) after (.ok o) ∧
    TemplateAudit.Exact dispatch after (invokeValue r (.object o) (.str op.name) extra) after
      (op.result b) :=
  ⟨FundamentalConstructors.boolean_direct ins.ctor free _,
   invoke_box (ins.boxed free _ _) (Heap.get_set ..)⟩


theorem prototype_constructor (ins : Installed r h) (args : List Value) :
    Runs dispatch h (invokeValue r (.object r.booleanProto) (key "constructor") args)
      h (.ok (.boolean ((argument args 0).toBoolean r.options.web))) := by
  obtain ⟨c,live,ord,typed,_⟩ := ins.prototype
  have link := ins.links.2.2
  simp only [own,live,Option.bind_some,Attributes.data] at link
  have found : TemplateAudit.Exact dispatch h (get r.booleanProto (key "constructor")) h
      (.object r.booleanConstructor) := by
    apply ProxyAudit.exact_data live _ link
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,ord,typed,ordinaryBody]
  exact Runs.bind_normal found.run (constructor_call ins)

end Ecma262.Runtime.BooleanAudit

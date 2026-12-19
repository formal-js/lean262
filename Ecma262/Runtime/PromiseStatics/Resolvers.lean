module

public import Ecma262.Runtime.PromiseStatics.Settlement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords
open PromiseAudit (fields put)
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {obj : ObjectId}
    {cap : PromiseCapability} {recv : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def blank (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}
def one (r : Realm) (cap : PromiseCapability) := put (blank r) (key "promise") cap.promise
def two (r : Realm) (cap : PromiseCapability) := put (one r cap) (key "resolve") cap.resolve

def result (r : Realm) (h : Heap) (obj : ObjectId) (cap : PromiseCapability) :=
  (((h.set obj (blank r)).set obj (one r cap)).set obj (two r cap)).set obj (fields r cap)

theorem properties (r : Realm) (h : Heap) (obj : ObjectId) (cap : PromiseCapability) :
    let z := result r h obj cap
    z.objects obj = some (fields r cap) ∧
    (fields r cap).flavor = .ordinary ∧
    (fields r cap).base.prototype = some r.objectProto ∧
    (fields r cap).base.extensible = true ∧
    (fields r cap).base.order = [key "promise",key "resolve",key "reject"] ∧
    own z obj (key "promise") = some ⟨.data (.object cap.promise) true,true,true⟩ ∧
    own z obj (key "resolve") = some ⟨.data (.object cap.resolve) true,true,true⟩ ∧
    own z obj (key "reject") = some ⟨.data (.object cap.reject) true,true,true⟩ := by
  have seen : (result r h obj cap).objects obj = some (fields r cap) := Heap.get_set ..
  refine ⟨seen,rfl,rfl,rfl,rfl,?_,?_,?_⟩ <;> rw [own,seen] <;> rfl

theorem untouched {other : ObjectId} (ne : other ≠ obj) :
    (result r h obj cap).objects other = h.objects other := by
  simp only [result,Heap.get_other _ _ _ _ ne]

private theorem data {c : Cell} (live : h.objects obj = some c)
    (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (ext : c.base.extensible = true) (k : Key) (value : ObjectId)
    (absent : c.base.own k = none) :
    TemplateAudit.Exact dispatch h (createDataPropertyOrThrow obj k (.object value))
      (h.set obj (put c k value)) () := by
  have update : TemplateAudit.Exact dispatch h (invoke obj (.defineOwn k (dataDescriptor (.object value))))
      (h.set obj (put c k value)) true := by
    intro z out
    rw [StringInstances.invoke_iff live (p := saveChange obj c (true,(put c k value).base))]
    · exact ArrayInstances.save_iff live _
    · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,plain,untyped,
        Ordinary.defineOwnProperty,Descriptor.validate,ext,absent,dataDescriptor]
      rfl
  intro z out
  simp only [createDataPropertyOrThrow,createDataProperty,checkSuccess,Bind.bind,
    ProxyAudit.exact_bind update]
  exact ArrayInstances.done_iff

theorem result_iff :
    Runs dispatch h (PromiseFn.resolversObject r cap) final out ↔
      ∃ obj, h.objects obj = none ∧ final = result r h obj cap ∧ out = .ok (.object obj) := by
  let tail (id : ObjectId) : Program Value := do
    createDataPropertyOrThrow id (key "promise") (.object cap.promise)
    createDataPropertyOrThrow id (key "resolve") (.object cap.resolve)
    createDataPropertyOrThrow id (key "reject") (.object cap.reject)
    return .object id
  have steps (id : ObjectId) :
      TemplateAudit.Exact dispatch (h.set id (blank r)) (tail id) (result r h id cap) (.object id) := by
    intro z answer
    have put1 := data (initial := initial) (host := host) (opts := opts) (policy := policy)
      (Heap.get_set h id (blank r)) rfl rfl rfl (key "promise") cap.promise rfl
    have put2 := data (initial := initial) (host := host) (opts := opts) (policy := policy)
      (Heap.get_set (h.set id (blank r)) id (one r cap)) rfl rfl rfl (key "resolve") cap.resolve rfl
    have put3 := data (initial := initial) (host := host) (opts := opts) (policy := policy)
      (Heap.get_set ((h.set id (blank r)).set id (one r cap)) id (two r cap)) rfl rfl rfl
      (key "reject") cap.reject rfl
    simp only [tail,Bind.bind]
    erw [ProxyAudit.exact_bind put1,ProxyAudit.exact_bind put2,ProxyAudit.exact_bind put3]
    exact ArrayInstances.done_iff
  change Runs _ _ (Program.bind (alloc (blank r)) tail) _ _ ↔ _
  rw [Conventions.question_iff]
  simp only [ArrayInstances.alloc_iff]
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,done⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq; exact ⟨_,free,(steps _ _ _).mp done⟩
    · contradiction
  · rintro ⟨_,free,rfl,rfl⟩; exact .inl ⟨_,_,⟨_,free,rfl,rfl⟩,(steps _).run⟩

def resolvers (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  fun h final out =>
    (∃ e, PromiseAudit.capability δ r recv h final (.error e) ∧ out = .error e) ∨
    ∃ mid cap obj, Supplied δ r recv h mid cap ∧ mid.objects obj = none ∧
      final = result r mid obj cap ∧ out = .ok (.object obj)

theorem with_resolvers :
    run dispatch (PromiseFn.withResolvers r recv) = resolvers dispatch r recv := by
  rw [PromiseAudit.static_resolvers]
  funext a z out; apply propext
  constructor
  · rintro (⟨_,_,made,go⟩|err)
    · obtain ⟨_,free,rfl,rfl⟩ := result_iff.mp go
      exact .inr ⟨_,_,_,supplied.mp made,free,rfl,rfl⟩
    · exact .inl err
  · rintro (err|⟨_,_,_,made,free,rfl,rfl⟩)
    · exact .inr err
    · exact .inl ⟨_,_,supplied.mpr made,result_iff.mpr ⟨_,free,rfl,rfl⟩⟩

end Ecma262.Runtime.PromiseStatics

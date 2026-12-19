module

public import Ecma262.Runtime.ObjectLiteralAudit.Numeric
public import Ecma262.Runtime.TemplateAudit.Operations
public import Ecma262.Runtime.JSONEvaluation

@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit.Fresh
open JSON.LiteralEvaluation (Ready data ready_create)
open TemplateAudit (Exact)

variable {h final : Heap} {obj : ObjectId} {a : Ordinary} {k : Key} {d : Descriptor}
    {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- The newly allocated literal object has no other slots or properties. -/
theorem initial_eq (r : Realm) :
    initial r = {base := Ordinary.create (some r.objectProto)} := rfl

def next (a : Ordinary) (k : Key) (d : Descriptor) :=
  a.put k (match a.own k with | none => d.complete | some p => d.merge p)

theorem accepted (ok : Ready a) (k : Key) (d : Descriptor) :
    a.defineOwnProperty k d = (true,next a k d) := by
  cases old : a.own k with
  | none => simp [Ordinary.defineOwnProperty,Descriptor.validate,old,ok.1,next]
  | some p => simp [Ordinary.defineOwnProperty,Descriptor.validate,old,Descriptor.allowed,
      ok.2 _ _ old,next]

theorem preserved (ok : Ready a) (k : Key) (conf : d.configurable = some true) :
    Ready (next a k d) := by
  refine ⟨ok.1,?_⟩
  intro j p found
  by_cases equal : j = k
  · subst j
    simp only [next,Ordinary.put,ite_true,Option.some.injEq] at found
    subst p
    split <;> simp [Descriptor.complete,Descriptor.merge,conf]
  · exact ok.2 j p (by simpa [next,Ordinary.put,equal] using found)

/-- The draft's assertions at each property creation hold locally under
the exact precondition that the target still is a fresh literal object.
All keys are covered, including symbols, repeated keys and array indices. -/
theorem definition (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (found : h.objects obj = some {base := a})
    (ok : Ready a) (k : Key) (d : Descriptor) :
    Exact (ecmaDispatch r opts host policy) h (definePropertyOrThrow obj k d)
      (h.set obj {base := next a k d}) () := by
  apply Exact.define
  intro last out
  rw [Conventions.method_iff]
  have dispatch : (ecmaDispatch r opts host policy).body h.contexts obj {base := a}
      (.defineOwn k d) = some (saveChange obj {base := a} (true,next a k d)) := by
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,accepted ok]
  constructor
  · rintro ⟨_,_,live,code,ran⟩
    rw [found] at live
    cases live
    rw [dispatch] at code
    cases code
    exact (ArrayInstances.save_iff found _).mp ran
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,found,dispatch,.step (.write found) .done⟩


theorem data_next (a : Ordinary) (k : Key) (v : Value) :
    next a k (dataDescriptor v) = a.put k (data v) := by
  unfold next
  cases a.own k with
  | none => rfl
  | some p => obtain ⟨(_|_),_,_⟩ := p <;> rfl

theorem data_exact (found : h.objects obj = some {base := a})
    (ok : Ready a) (k : Key) (v : Value) :
    Exact (ecmaDispatch r opts host policy) h (createDataPropertyOrThrow obj k v)
      (h.set obj {base := a.put k (data v)}) () := by
  rw [← data_next]
  exact definition _ _ _ _ found ok _ _

theorem method_preserves (ok : Ready a) (kind : Kind) (fn : ObjectId) :
    Ready (next a k (kind.descriptor fn)) := by
  apply preserved ok
  rcases kind with (_|_|_|_)|_ <;> rfl

theorem getter_after_setter (a : Ordinary) (k : Key) (getter setter : ObjectId) :
    let withSet := next a k ((Kind.standard .setter).descriptor setter)
    let withBoth := next withSet k ((Kind.standard .getter).descriptor getter)
    withBoth.own k = some ⟨.accessor (some getter) (some setter),true,true⟩ := by
  simp only [next,Ordinary.put,ite_true]
  cases a.own k with
  | none => rfl
  | some p => obtain ⟨(_|_),_,_⟩ := p <;> rfl

theorem setter_after_getter (a : Ordinary) (k : Key) (getter setter : ObjectId) :
    let withGet := next a k ((Kind.standard .getter).descriptor getter)
    let withBoth := next withGet k ((Kind.standard .setter).descriptor setter)
    withBoth.own k = some ⟨.accessor (some getter) (some setter),true,true⟩ := by
  simp only [next,Ordinary.put,ite_true]
  cases a.own k with
  | none => rfl
  | some p => obtain ⟨(_|_),_,_⟩ := p <;> rfl


open JSON.LiteralEvaluation (materialize programs putField ready_put objectTail object_cons
  materialized_proto materialized_own)

/-- Retain the individual writes rather than combining them. The heap
tracks enumeration changes independently of its current property map. -/
def writes (obj : ObjectId) (h : Heap) (a : Ordinary) : List (JSString × Value) → Heap
  | [] => h
  | field :: fields =>
    let b := putField a field
    writes obj (h.set obj {base := b}) b fields

theorem writes_cell (fields : List (JSString × Value)) (found : h.objects obj = some {base := a}) :
    (writes obj h a fields).objects obj = some {base := materialize a fields} := by
  induction fields generalizing h a with
  | nil => exact found
  | cons f fs ih =>
    exact ih (h := h.set obj {base := putField a f}) (a := putField a f) (Heap.get_set ..)

theorem writes_exact (fields : List (JSString × Value)) (found : h.objects obj = some {base := a})
    (ok : Ready a) :
    Exact (ecmaDispatch r opts host policy) h (objectTail obj (programs fields))
      (writes obj h a fields) (.object obj) := by
  induction fields generalizing h a with
  | nil => exact .done _ _ _
  | cons field fields ih =>
    obtain ⟨name,v⟩ := field
    change Exact _ _ (objectTail obj ((name,.done v) :: programs fields)) _ _
    rw [object_cons]
    change Exact _ _ (Program.bind (createDataPropertyOrThrow obj (.str name) v)
      (fun _ => objectTail obj (programs fields))) _ _
    exact Exact.bind (data_exact found ok (.str name) v)
      (ih (a := putField a (name,v)) (Heap.get_set ..) (ready_put _ _ ok))

def written (r : Realm) (h : Heap) (obj : ObjectId) (fields : List (JSString × Value)) : Heap :=
  writes obj (h.set obj (initial r)) (Ordinary.create (some r.objectProto)) fields

theorem ecma_json (fields : List (JSString × Value)) :
    Runs (ecmaDispatch r opts host policy) h (JSON.evalObject r (programs fields)) final answer ↔
      ∃ obj, h.objects obj = none ∧ final = written r h obj fields ∧ answer = .ok (.object obj) := by
  change Runs _ h (Program.bind (alloc (initial r)) (fun o => objectTail o (programs fields))) _ _ ↔ _
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,alloc,rest⟩|⟨_,bad,_⟩)
    · obtain ⟨_,fresh,rfl,eq⟩ := ArrayInstances.alloc_iff.mp alloc
      cases eq
      exact ⟨_,fresh,(writes_exact fields (Heap.get_set ..) (ready_create _) _ _).mp rest⟩
    · obtain ⟨_,_,_,eq⟩ := ArrayInstances.alloc_iff.mp bad
      contradiction
  · rintro ⟨obj,fresh,rfl,rfl⟩
    exact .inl ⟨_,_,.step (.alloc fresh) .done,
      (writes_exact fields (Heap.get_set ..) (ready_create _)).run⟩


theorem written_properties (r : Realm) (h : Heap) (obj : ObjectId)
    (fields : List (JSString × Value)) :
    ∃ result : Ordinary,
      (written r h obj fields).objects obj = some {base := result} ∧
      result.prototype = some r.objectProto ∧
      ∀ name, result.own (.str name) = (JSON.lastDefinition fields name).map data := by
  refine ⟨_,writes_cell fields (h := h.set obj (initial r))
    (a := Ordinary.create (some r.objectProto)) (Heap.get_set ..),materialized_proto _ _,?_⟩
  intro name
  rw [materialized_own]
  cases JSON.lastDefinition fields name <;> rfl

end Ecma262.Runtime.ObjectLiteralAudit.Fresh

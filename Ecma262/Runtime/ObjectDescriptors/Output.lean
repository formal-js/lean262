module

public import Ecma262.Runtime.ObjectDescriptors.Query
public import Ecma262.Runtime.ObjectLiteralAudit.Fresh

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

open JSON.LiteralEvaluation (Ready data ready_create)
open ObjectLiteralAudit.Fresh (preserved data_next data_exact)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Heap.set also updates enumeration histories. Retain each of these
updates, even when all fields in the list have the same destination. -/
def fill (o : ObjectId) : Heap → Ordinary → List (Key × Value) → Heap
  | h, _, [] => h
  | h, b, (k,v) :: rest =>
    let next := b.put k (data v)
    fill o (h.set o {base := next}) next rest

def shape (b : Ordinary) (xs : List (Key × Value)) :=
  xs.foldl (fun a entry => a.put entry.1 (data entry.2)) b

theorem shape_at (xs : List (Key × Value)) {b : Ordinary}
    (found : h.objects o = some {base := b}) :
    (fill o h b xs).objects o = some {base := shape b xs} := by
  induction xs generalizing h b with
  | nil => exact found
  | cons kv xs ih =>
    obtain ⟨k,v⟩ := kv
    exact ih (Heap.get_set _ _ _)

theorem publish_iff (xs : List (Key × Value)) {b : Ordinary}
    (found : h.objects o = some {base := b}) (ok : Ready b) :
    publish dispatch o xs h final out ↔
      final = fill o h b xs ∧ out = .ok (.object o) := by
  induction xs generalizing h b with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨k,v⟩ := kv
    let b' := b.put k (data v)
    have ok' : Ready b' := by
      unfold b'
      rw [← data_next]
      exact preserved ok _ rfl
    have step : ∀ last result, put dispatch o k v h last result ↔
        last = h.set o {base := b'} ∧ result = .ok () := by
      rw [← run_put]
      exact data_exact found ok _ _
    rw [publish,followed]
    simp [step]
    exact ih (Heap.get_set _ _ _) ok'

def resultHeap (r : Realm) (h : Heap) (o : ObjectId) (d : Descriptor) :=
  let b := Ordinary.create (some r.objectProto)
  fill o (h.set o {base := b}) b (entries d)

theorem output_shape (r : Realm) (h : Heap) (o : ObjectId) (d : Descriptor) :
    (resultHeap r h o d).objects o =
      some {base := shape (Ordinary.create (some r.objectProto)) (entries d)} :=
  shape_at _ (Heap.get_set _ _ _)

/-- For a present descriptor every finite run returns a fresh ordinary
object. In particular none of the asserted definitions can throw. -/
theorem output_iff (d : Descriptor) :
    Runs dispatch h (fromPropertyDescriptor r (some d)) final out ↔
      ∃ o, h.objects o = none ∧ final = resultHeap r h o d ∧ out = .ok (.object o) := by
  change run _ _ _ _ _ ↔ _
  rw [run_expose,expose,followed]
  constructor
  · rintro (⟨m,obj,⟨id,free,rfl,eq⟩,rest⟩|⟨e,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      exact ⟨obj,free,(publish_iff _ (Heap.get_set _ _ _) (ready_create _)).mp rest⟩
    · contradiction
  · rintro ⟨o,free,rfl,rfl⟩
    exact .inl ⟨_,o,⟨o,free,rfl,rfl⟩,
      (publish_iff _ (Heap.get_set _ _ _) (ready_create _)).mpr ⟨rfl,rfl⟩⟩


theorem result_order (r : Realm) (prop : Property) :
    (shape (Ordinary.create (some r.objectProto)) (entries (fullDescriptor prop))).order =
      match prop.fields with
      | .data .. => [key "value",key "writable",key "enumerable",key "configurable"]
      | .accessor .. => [key "get",key "set",key "enumerable",key "configurable"] := by
  obtain ⟨(_|_),_,_⟩ := prop
  all_goals
    simp only [entries,fullDescriptor,List.cons_append,List.nil_append,List.filterMap_cons,
      List.filterMap_nil,Option.map,shape,List.foldl_cons,List.foldl_nil,Ordinary.put,Ordinary.create]
    decide

private theorem own_iff {b : Ordinary} (found : h.objects o = some {base := b}) (k : Key) :
    method dispatch o (.own k) h final out ↔ final = h ∧ out = .ok (b.own k) := by
  constructor
  · rintro ⟨c,body,live,code,go⟩
    rw [found] at live
    cases live
    have solve : (dispatch).body h.contexts o {base := b} (.own k) = some (.done (b.own k)) := rfl
    rw [solve] at code
    cases code
    exact EnvironmentRecords.finish_iff.mp go
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,found,rfl,.done⟩

theorem ordinary_descriptor {b : Ordinary} (found : h.objects o = some {base := b}) (k : Key) :
    Runs dispatch h (ObjectFn.getOwnPropertyDescriptor r (.object o) (keyValue k)) final out ↔
      match b.own k with
      | none => final = h ∧ out = .ok .undefined
      | some prop => ∃ id, h.objects id = none ∧
          final = resultHeap r h id (fullDescriptor prop) ∧ out = .ok (.object id) := by
  change run _ _ _ _ _ ↔ _
  rw [describe_key,ownDescription,followed]
  simp [own_iff found,and_assoc]
  cases b.own k with
  | none => rfl
  | some prop =>
    simp only [Option.map]
    rw [← output_iff (initial := initial) (opts := opts) (host := host) (policy := policy)]
    change _ ↔ run _ _ _ _ _
    rw [run_expose]

theorem ordinary_has {b : Ordinary} (found : h.objects o = some {base := b}) (k : Key) :
    Runs dispatch h (ObjectFn.hasOwn r (.object o) (keyValue k)) final out ↔
      final = h ∧ out = .ok (.boolean (b.own k).isSome) := by
  change run _ _ _ _ _ ↔ _
  rw [has_key,followed]
  simp [own_iff found,success,and_assoc]

end Ecma262.Runtime.ObjectDescriptors

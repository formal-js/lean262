module

public import Ecma262.Runtime.PromiseElements.Decrement
public import Ecma262.Runtime.ProxyAudit.Revocation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {δ : Dispatch} {h f : Heap} {o err : ObjectId} {cap : PromiseCapability}
    {items : List Value} {v : Value} {reject : Bool} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def status (reject : Bool) := Value.string (if reject then lit "rejected" else lit "fulfilled")
def field (reject : Bool) := if reject then key "reason" else key "value"

def first (r : Realm) (reject : Bool) : Cell :=
  {base := (ProxyAudit.empty r).base.put (key "status") ⟨.data (status reject) true,true,true⟩}

def result (r : Realm) (reject : Bool) (v : Value) : Cell :=
  {base := (first r reject).base.put (field reject) ⟨.data v true,true,true⟩}

def publish (h : Heap) (r : Realm) (o : ObjectId) (reject : Bool) (v : Value) :=
  ((h.set o (ProxyAudit.empty r)).set o (first r reject)).set o (result r reject v)

theorem attributes (r : Realm) (reject : Bool) (v : Value) :
    let c := result r reject v
    c.base.prototype = some r.objectProto ∧
    c.base.order = [key "status",field reject] ∧
    c.base.own (key "status") = some ⟨.data (status reject) true,true,true⟩ ∧
    c.base.own (field reject) = some ⟨.data v true,true,true⟩ ∧
    c.base.own (field (!reject)) = none := by
  cases reject <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def snapshot (r : Realm) (reject : Bool) (v : Value) : Effect Value := fun h f out =>
  ∃ o, h.objects o = none ∧ f = publish h r o reject v ∧ out = .ok (.object o)

private def fields (o : ObjectId) (reject : Bool) (v : Value) : Program Value := do
  createDataPropertyOrThrow o (key "status") (status reject)
  createDataPropertyOrThrow o (field reject) v
  return .object o

theorem run_snapshot :
    run dispatch (PromiseCombinators.snapshot r reject v) = snapshot r reject v := by
  have exactFields (o : ObjectId) (h : Heap) : Exact dispatch (h.set o (ProxyAudit.empty r))
      (fields o reject v) (publish h r o reject v) (.object o) := by
    let m := (h.set o (ProxyAudit.empty r)).set o (first r reject)
    have a : Exact dispatch (h.set o (ProxyAudit.empty r))
        (createDataPropertyOrThrow o (key "status") (status reject)) m () :=
      ProxyAudit.field (b := (ProxyAudit.empty r).base) (Heap.get_set ..) rfl
    have b : Exact dispatch m (createDataPropertyOrThrow o (field reject) v)
        (publish h r o reject v) () := by
      apply ProxyAudit.field (b := (first r reject).base) (Heap.get_set ..)
      cases reject <;> rfl
    intro last out
    simp only [fields,Bind.bind,ProxyAudit.exact_bind a,ProxyAudit.exact_bind b]
    exact ArrayInstances.done_iff
  change run _ (Program.bind (alloc (ProxyAudit.empty r)) (fun o => fields o reject v)) = _
  rw [run_bind,run_alloc]
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,_,⟨_,fresh,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,fresh,(exactFields _ _ _ _).mp more⟩
  · rintro ⟨o,free,rfl,rfl⟩
    exact .inl ⟨_,o,⟨o,free,rfl,rfl⟩,(exactFields o h).run⟩

theorem placed_frame {i : Nat} {c : Cell} (p : ObjectLists.Placed o h c i items f) :
    f.promiseRecords = h.promiseRecords ∧ ∀ z, z ≠ o → f.objects z = h.objects z := by
  induction items generalizing i c h with
  | nil =>
    rw [ObjectLists.Placed] at p; subst f
    exact ⟨rfl,fun _ _ => rfl⟩
  | cons v vs ih =>
    rw [ObjectLists.Placed] at p
    obtain ⟨_,_,tail⟩ := p
    obtain ⟨records,frame⟩ := ih tail
    exact ⟨records,fun z ne => (frame z ne).trans (Heap.get_other _ _ _ _ ne)⟩

def blankError (r : Realm) := errorCell (r.errorProto .aggregate)
def aggregate (r : Realm) (o : ObjectId) : Cell :=
  {blankError r with base := (blankError r).base.put (key "errors") ⟨.data (.object o) true,false,true⟩}

theorem aggregate_shape (r : Realm) (o : ObjectId) :
    let c := aggregate r o
    c.errorData = true ∧ c.base.prototype = some (r.errorProto .aggregate) ∧
      c.base.order = [key "errors"] ∧
      c.base.own (key "errors") = some ⟨.data (.object o) true,false,true⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem define_errors (found : h.objects err = some (blankError r)) (o : ObjectId) :
    Exact dispatch h (createNonEnumerableDataPropertyOrThrow err (key "errors") (.object o))
      (h.set err (aggregate r o)) () := by
  apply Exact.define
  intro last answer
  rw [StringInstances.invoke_iff found (p := saveChange err (blankError r)
      (true,(aggregate r o).base)) rfl,ArrayInstances.save_iff found]
  rfl

/-- Allocate the AggregateError before constructing its errors array.
The final call sees the completed descriptor on the same fresh object.
There is no abrupt path through either creation algorithm. -/
theorem any_iff :
    Runs dispatch h (PromiseCombinators.settle r .any cap items) f out ↔
      ∃ err o mid, h.objects err = none ∧
        ObjectLists.array r items (h.set err (blankError r)) mid (.ok o) ∧
        err ≠ o ∧ mid.objects err = some (blankError r) ∧
        Runs dispatch (mid.set err (aggregate r o))
          (call (.object cap.reject) .undefined [.object err]) f out := by
  unfold PromiseCombinators.settle
  simp only [Bind.bind,Conventions.question_iff]
  constructor
  · rintro (⟨_,err,allocates,(⟨mid,o,made,tail⟩|⟨_,made,_⟩)⟩|⟨_,allocates,_⟩)
    · rw [←run,run_alloc] at allocates
      obtain ⟨_,fresh,rfl,eq⟩ := allocates
      cases eq
      rw [←run,ObjectLists.run_array (TemplateAudit.ecma initial opts host policy)] at made
      obtain ⟨_,vacant,equal,placed⟩ := made
      cases equal
      have ne := (ProxyAudit.vacancy.mp vacant).1.symm
      have seen := ((placed_frame placed).2 _ ne).trans
        ((Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..))
      have go := (ProxyAudit.exact_bind (out := out) (final := f) (define_errors (r := r) (initial := initial)
        (opts := opts) (host := host) (policy := policy) seen o)
        (k := fun _ => call (.object cap.reject) .undefined [.object err]))
      rw [Conventions.question_iff] at go
      exact ⟨err,o,mid,fresh,⟨_,vacant,rfl,placed⟩,ne,seen,go.mp tail⟩
    · rw [←run,ObjectLists.run_array (TemplateAudit.ecma initial opts host policy)] at made
      obtain ⟨_,_,eq,_⟩ := made; cases eq
    · rw [←run,run_alloc] at allocates
      obtain ⟨_,_,_,eq⟩ := allocates; cases eq
  · rintro ⟨err,o,mid,fresh,made,_,found,call⟩
    rw [←ObjectLists.run_array (TemplateAudit.ecma initial opts host policy)] at made
    exact .inl ⟨_,_,.step (.alloc fresh) .done,.inl ⟨_,_,made,
      .inl ⟨_,_,(define_errors found o).run,call⟩⟩⟩

end Ecma262.Runtime.PromiseElements

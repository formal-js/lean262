module

public import Ecma262.Runtime.TypedCallbacks.Shrink

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

namespace Shrink
open WeakConstructors (Entry enter)
open TypedConstructors (currentRealm)
open TypedIndex (fixed_validate)
open BufferConstructors (localSlots)
open DestructuringAudit.Fresh (data)

variable {b : ObjectId} {label : JSString}

theorem notIndex (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (typedArrayKey r (key "constructor")) h (.ok none) := by
  apply (Index.canonical_runs r.options (lit "constructor") δ h h _).mpr
  refine ⟨rfl,_,rfl,?_⟩
  unfold Index.Canonical
  rw [ite_eq_right (by decide)]
  refine ⟨lit "NaN",?_,?_⟩
  · rfl
  · rw [ite_eq_right (by decide)]

theorem bad_species (typed : h.objects o = some (view r b)) (n : Nat) :
    species (ecmaDispatch r) r o n h h (.error (.fault .typeError)) := by
  let current := currentRealm h r
  let k := key "constructor"
  have own : Runs (ecmaDispatch r) h (invoke o (.own k)) h (.ok (some (data .null))) := by
    apply (StringInstances.invoke_iff typed (p := typedOwn current o (view r b) k) rfl).mpr
    exact Runs.bind_normal (notIndex current _ h) .done
  have read : Runs (ecmaDispatch r) h (get o k) h (.ok .null) := by
    apply (StringInstances.invoke_iff typed (p := typedGet current o k (.object o)) rfl).mpr
    apply Runs.bind_normal (notIndex current _ h)
    exact Runs.bind_normal own .done
  have slots : Runs (ecmaDispatch r) h (typedArraySlots o) h (.ok (fixedTypedArray b .u8 0 2)) := by
    refine .step (.read typed) ?_
    exact .done
  unfold species run typedArraySpeciesCreate
  apply Runs.bind_normal slots
  simp only [speciesConstructor,Bind.bind,Program.bind_assoc]
  exact Runs.bind_normal read .done

theorem fails (cb : Callback r h fn label) (typed : h.objects o = some (view r b))
    (seen : h.objects b = some (initial r)) (filter : Bool) :
    effect (ecmaDispatch r) r (if filter then .filter else .map) (.object o)
      [.object fn,.object b] h (if filter then second h r b else h) (.error (.fault .typeError)) := by
  let w : TypedWitness := ⟨o,fixedTypedArray b .u8 0 2,some 2⟩
  have start : run (ecmaDispatch r) (validateTypedArray (.object o) .sc) h h (.ok w) := by
    rw [TypedIndex.run_validate]
    exact (fixed_validate (view := fixedTypedArray b .u8 0 2) (b := localSlots 2 (some 2))
      typed rfl seen rfl rfl).mpr ⟨rfl,rfl⟩
  refine .inl ⟨_,w,start,.inl ⟨_,_,ArrayCallbacks.callback cb,?_⟩⟩
  cases filter
  · exact .inr ⟨_,.inr ⟨_,bad_species typed 2,rfl⟩,rfl⟩
  · have diff : o ≠ b := by
      rintro rfl
      have eq := congrArg Cell.typedArray (Option.some.inj (typed.symm.trans seen))
      contradiction
    have same : (second h r b).objects o = some (view r b) :=
      (Heap.get_other _ _ _ _ diff).trans ((Heap.get_other _ _ _ _ diff).trans typed)
    obtain ⟨one,two⟩ := visits cb typed seen .filter (by simp)
    refine .inl ⟨_,.filter,⟨rfl,rfl⟩,?_⟩
    apply (Prefix.cons one rfl (.cons two rfl .nil)).run (n := 0) (kept := [])
    exact .inr ⟨_,bad_species same 0,rfl⟩

/-- Same abrupt completion and invalid constructor on the same source.
Map fails before either call. Filter runs both calls first and only then
throws. The two retired blocks make the difference observable in the heap. -/
theorem public_fail {access : SharedAccess} (ins : TypedConstructors.Abstract r h)
    (buffers : BufferConstructors.Record r h false access) (free : h.objects err = none)
    (typed : h.objects o = some (view r b)) (seen : h.objects b = some (initial r)) :
    ∃ cb, StandardObjects.own h r.arrayBufferProto (key "resize") =
        some (StandardObjects.Attributes.data {} (.object cb)) ∧
      ∀ filter : Bool, let name := if filter then lit "filter" else lit "map"
        let last := if filter then second h r b else h
        Runs (ecmaDispatch r) h (TypedPublic.publicCall r name (.object o) [.object cb,.object b])
          (last.set err (errorCell (r.errorProto (.native .typeError))))
          (.error (.thrown (.object err))) := by
  obtain ⟨cb,label,desc,_,entry⟩ := buffers.methods (lit "resize",some 1,.resize) (by decide +kernel)
  refine ⟨cb,desc,?_⟩
  intro filter
  have ne : err ≠ b := by rintro rfl; rw [seen] at free; contradiction
  have space : (second h r b).objects err = none :=
    (Heap.get_other _ _ _ _ ne).trans ((Heap.get_other _ _ _ _ ne).trans free)
  obtain ⟨id,_,iff⟩ := installed (caller := r) (opts := {}) (host := {}) (policy := none)
      ins (if filter then .filter else .map) (.object o) [.object cb,.object b]
  have after : Callback r (enter h r id) cb label := Entry.after entry rfl
  have raw := fails after typed seen filter
  cases filter
  · exact (iff _ _).mpr ⟨_,_,_,raw,⟨err,free,rfl,rfl⟩,rfl⟩
  · exact (iff _ _).mpr ⟨_,_,_,raw,⟨err,space,rfl,rfl⟩,rfl⟩

end Shrink
end Ecma262.Runtime.TypedCallbacks

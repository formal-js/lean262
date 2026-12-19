module

public import Ecma262.Runtime.TypedConstructorsAbstract
public import Ecma262.Runtime.TypedConstructorsCreation
public import Ecma262.Runtime.TypedConstructorsStore

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer StandardObjects
open WeakConstructors (wrap enter active)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {e : Element} {o : ObjectId}
    {recv : Value} {args : List Value} {nt : Option ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Abstract.call_iff (installed : Abstract r h) :
    Runs dispatch h (call (.object r.typedArrayConstructor) recv args) final out ↔
    Runs dispatch h (wrap r r.typedArrayConstructor (.raise .typeError)) final out := by
  rw [installed.ctor.call_iff]
  rfl

theorem Abstract.construct_iff (installed : Abstract r h) :
    Runs dispatch h (construct r.typedArrayConstructor args nt) final out ↔
    Runs dispatch h (wrap r r.typedArrayConstructor (.raise .typeError)) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := installed.ctor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Abstract.reject_call (installed : Abstract r h) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object r.typedArrayConstructor) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.call_iff.mpr
  exact withContext_restores _ h ((enter h r r.typedArrayConstructor).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Abstract.reject_construct (installed : Abstract r h) (fresh : h.objects o = none)
    (args : List Value) (nt : Option ObjectId) :
    Runs dispatch h (construct r.typedArrayConstructor args nt)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.construct_iff.mpr
  exact withContext_restores _ h ((enter h r r.typedArrayConstructor).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Abstract.species_call (installed : Abstract r h) (v : Value) :
    ∃ o, own h r.typedArrayConstructor (.sym r.speciesSymbol) =
        some ⟨.accessor (some o) none,false,true⟩ ∧
      Runs dispatch h (call (.object o) v []) h (.ok v) := by
  obtain ⟨o,prop,entry⟩ := installed.species
  exact ⟨o,prop,entry.call_iff.mpr (withContext_restores _ h (enter h r o) _ _ _
    (Runs.expose_normal r .done))⟩

theorem Record.bytes_get (installed : Record r h e) :
    Runs dispatch h (get (r.typedConstructor e) (key "BYTES_PER_ELEMENT")) h
        (.ok (.number (.ofInt e.size))) ∧
    Runs dispatch h (get (r.typedProto e) (key "BYTES_PER_ELEMENT")) h
        (.ok (.number (.ofInt e.size))) := by
  constructor
  · obtain ⟨c,found,_,tag,_⟩ := installed.constructor
    have prop := installed.ctorBytes
    simp only [own,found,Option.bind_some,bytes,constant,Attributes.data] at prop
    exact (data_get found tag prop).mpr ⟨rfl,rfl⟩
  · obtain ⟨c,found,tag,bare,_⟩ := installed.ordinary
    have prop := installed.protoBytes
    simp only [own,found,Option.bind_some] at prop
    refine .step (.invoke found
      (body := ordinaryGet (r.typedProto e) (key "BYTES_PER_ELEMENT") (.object (r.typedProto e)))
      ?_ ?_) .done
    · simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody]
    · refine .step (.invoke found (body := .done (some (bytes e))) ?_ .done) .done
      simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody,prop]

/-- Construction cannot overwrite an existing constructor or prototype. -/
theorem preserved {b id : ObjectId} {c : Cell}
    (fresh : h.objects o = none) (free : h.objects b = none)
    (found : h.objects id = some c) (r : Realm) (e : Element) (n : Nat) :
    (finished h r e o b n).objects id = some c := by
  have no : id ≠ o := by rintro rfl; simp [found] at fresh
  have nb : id ≠ b := by rintro rfl; simp [found] at free
  simp only [finished,BufferConstructors.ready,Option.isSome_none,Bool.false_eq_true,ite_false,
    BufferConstructors.staged,staged,Heap.get_other _ _ _ _ no,Heap.get_other _ _ _ _ nb,found]

theorem bytes_key (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (typedArrayKey r (key "BYTES_PER_ELEMENT")) h (.ok none) := by
  apply (Index.canonical_runs r.options (lit "BYTES_PER_ELEMENT") δ h h _).mpr
  refine ⟨rfl,_,rfl,?_⟩
  unfold Index.Canonical
  rw [ite_eq_right (by decide)]
  refine ⟨lit "NaN",?_,?_⟩
  · rfl
  · rw [ite_eq_right (by decide)]

theorem Record.inherited_bytes {b : ObjectId} (installed : Record r h e)
    (fresh : h.objects o = none) (free : h.objects b = none) (n : Nat) :
    let f := finished h r e o b n
    Runs dispatch f (get o (key "BYTES_PER_ELEMENT")) f (.ok (.number (.ofInt e.size))) := by
  intro f
  let k := key "BYTES_PER_ELEMENT"
  let v := instanceCell (r.typedProto e) (fixedTypedArray b e 0 n)
  let current := currentRealm f initial
  obtain ⟨c,found,tag,bare,_⟩ := installed.ordinary
  have prop := installed.protoBytes
  simp only [own,found,Option.bind_some] at prop
  have proto : f.objects (r.typedProto e) = some c := preserved fresh free found r e n
  have view : f.objects o = some v := finished_view ..
  have none : Runs dispatch f (invoke o (.own k)) f (.ok none) := by
    apply (StringInstances.invoke_iff view (p := typedOwn current o v k) rfl).mpr
    exact Runs.bind_normal (bytes_key current dispatch f) .done
  apply (StringInstances.invoke_iff view (p := typedGet current o k (.object o)) rfl).mpr
  apply Runs.bind_normal (bytes_key current dispatch f)
  apply Runs.bind_normal none
  refine .step (.invoke view (body := .done (some (r.typedProto e))) rfl .done) ?_
  refine .step (.invoke proto (body := ordinaryGet (r.typedProto e) k (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody]
  · refine .step (.invoke proto (body := .done (some (bytes e))) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody,k,prop]

/-- Length construction, inherited byte width, fresh element, assignment
and subsequent read through public internal methods. The fresh identities
remain explicit, as do the resulting heap and the numeric conversion. -/
theorem Record.roundtrip {access : SharedAccess} {n i : Nat} {b : ObjectId} {k : Key}
    {choice : NumericText.Choice} {num : Numeric}
    (installed : Record r h e) (buffer : BufferConstructors.Record r h false access)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b)
    (fits : e.size * n < 2^53) (name : Index.IntegerIndex choice k i)
    (inside : i < n) (good : e.compatible num) (tail : List Value) :
    let d := ecmaDispatch r
    let f := finished h r e o b n
    Runs d h (construct (r.typedConstructor e) (.number (Number.ofInt n) :: tail)) f (.ok o) ∧
    Zeroed f r e o b n ∧
    Runs d f (get o (key "BYTES_PER_ELEMENT")) f (.ok (.number (.ofInt e.size))) ∧
    Runs d f (get o k) f (.ok (typedValue (zero e))) ∧
    ∃ updated result, Runs d f (invoke o (.set k (typedValue num) (.object o))) updated (.ok true) ∧
      operation r.options (typedValue num) e = .done result ∧
      Runs d updated (get o k) updated (.ok (typedValue result)) := by
  intro d f
  have positive : 1 ≤ e.size := by
    cases e with | float fmt => cases fmt <;> decide | _ => decide
  have small : n < 2^53 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ positive) fits
  have fixed : Zeroed f r e o b n :=
    ⟨ne,finished_view ..,finished_buffer _ _ _ _ _ _ ne,fits⟩
  have lookup := (fixed.observations (initial := r) (opts := {}) (host := {}) (policy := none)
    name (.object o)).1
  rw [ite_eq_left inside] at lookup
  obtain ⟨set,_,result,convert,read⟩ := fixed.localBuffer.set_get (initial := r) (opts := {})
    (host := {}) (policy := none) name inside good
  exact ⟨installed.construct_sized buffer (Sized.number _ small tail) fresh free ne fits,
    fixed,installed.inherited_bytes fresh free n,lookup,_,result,set,convert,read⟩

end Ecma262.Runtime.TypedConstructors

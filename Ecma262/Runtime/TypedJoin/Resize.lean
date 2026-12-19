module

public import Ecma262.Runtime.TypedJoin.After
public import Ecma262.Runtime.BufferConstructors.Resize

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

namespace Resize
open BufferConstructors (localSlots)
open BufferConstructors.Resize (store updated after_receiver checked_iff)
open DataBlocks (zeros)
open ArrayJoin (delimiter)

variable {buf : ObjectId}

/-- Use the backing ArrayBuffer itself as the separator. Its own
toString is the built-in ArrayBuffer.prototype.resize. The default
string-hint call passes no arguments, hence ToIndex(undefined) is 0. -/
def separator (fn : ObjectId) : Cell :=
  {base := (Ordinary.create none).put toStringKey ⟨.data (.object fn) true,true,true⟩,
   buffer := some (localSlots 2 (some 2))}

def view (r : Realm) (buf : ObjectId) :=
  instanceCell (r.typedProto .u8) (fixedTypedArray buf .u8 0 2)

def resized (h : Heap) (buf fn : ObjectId) :=
  store h buf (separator fn) (localSlots 2 (some 2)) (zeros 2) 0

theorem resize (entry : Entry r h fn (.arrayBuffer .resize) label 1 false)
    (found : h.objects buf = some (separator fn)) :
    method (ecmaDispatch r) fn (.call (.object buf) []) h (resized h buf fn) (.ok .undefined) := by
  obtain ⟨f,see,owner,tag,_,_⟩ := entry.live
  let inside := enter h r fn
  have actual : Runs (ecmaDispatch r) inside (resizeArrayBuffer r (.object buf) .undefined)
      (resized inside buf fn) (.ok .undefined) := by
    have known : inside.objects buf = some (separator fn) := found
    apply (after_receiver (b := localSlots 2 (some 2)) (cap := 2) known rfl rfl rfl).mpr
    change Runs _ _ (BufferConstructors.Resize.checked buf 0) _ _
    apply (checked_iff (b := localSlots 2 (some 2)) (xs := zeros 2) (cap := 2) known rfl rfl rfl rfl rfl).mpr
    exact ⟨rfl,rfl⟩
  refine ⟨f,wrap r fn (resizeArrayBuffer r (.object buf) .undefined),see,?_,?_⟩
  · simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
    rfl
  · exact withContext_restores _ h (resized inside buf fn) _ _ _ (Runs.expose_normal r actual)

theorem conversion (entry : Entry r h fn (.arrayBuffer .resize) label 1 false)
    (found : h.objects buf = some (separator fn)) :
    delimiter (ecmaDispatch r) r (.object buf) h (resized h buf fn) (.ok (lit "undefined")) := by
  obtain ⟨f,see,_,_,enabled,_⟩ := entry.live
  have symbol : method (ecmaDispatch r) buf (.get (.sym r.options.toPrimitiveSymbol) (.object buf))
      h h (.ok .undefined) := by
    apply (ArrayJoin.lookup found rfl rfl (by simp [separator,Ordinary.put,Ordinary.create,toStringKey]) _).mpr
    exact ⟨rfl,rfl⟩
  have lookup : method (ecmaDispatch r) buf (.get toStringKey (.object buf)) h h (.ok (.object fn)) := by
    rw [← run_invoke]
    exact (ProxyAudit.exact_data (w := true) (e := true) (b := true) found
      ⟨rfl,fun _ => rfl⟩ (by simp [separator,Ordinary.put]) _).run
  refine .inl ⟨h,.undefined,symbol,?_⟩
  refine .inl ⟨h,.object fn,lookup,?_⟩
  refine .inl ⟨h,f,⟨_,see,rfl,rfl⟩,?_⟩
  simp only [enabled]
  exact .inl ⟨_,.undefined,resize entry found,rfl,rfl⟩


theorem conditional (entry : Entry r h fn (.arrayBuffer .resize) label 1 false)
    (found : h.objects buf = some (separator fn)) (typed : h.objects o = some (view r buf))
    (distinct : o ≠ buf) :
    Runs (ecmaDispatch r) h (TypedFn.join r (.object o) (.object buf))
      (resized h buf fn) (.ok (.string (lit "undefined"))) := by
  have before : Current h o (fixedTypedArray buf .u8 0 2) (localSlots 2 (some 2)) :=
    ⟨⟨_,typed,rfl,rfl⟩,⟨_,found,rfl⟩,rfl⟩
  have after : Current (resized h buf fn) o (fixedTypedArray buf .u8 0 2)
      (updated (localSlots 2 (some 2)) (zeros 2) 0) :=
    ⟨⟨_,(Heap.get_other _ _ _ _ distinct).trans typed,rfl,rfl⟩,⟨_,Heap.get_set ..,rfl⟩,rfl⟩
  obtain ⟨s,units,done⟩ := after_separator before (fits.mp rfl)
    (by change 2 < 2^53; decide) (conversion entry found) after (.inl rfl)
    (by change (2-1)*9 < 2^53; decide)
  have result : s = lit "undefined" := Subtype.ext units
  rw [result] at done
  exact done

def fresh (r : Realm) (h : Heap) (o buf fn : ObjectId) :=
  (h.set buf (separator fn)).set o (view r buf)

/-- An actual public-call execution with the installed resize method
as a conversion hook. The initial Uint8Array contains two zeroes.
The hook shrinks its buffer to zero before the first indexed Get.
Both elements subsequently read as undefined, so the resulting nine
code units come entirely from the separator. -/
theorem scenario {access : SharedAccess} (ins : Abstract r h)
    (buffers : BufferConstructors.Record r h false access)
    (space : h.objects o = none) (free : h.objects buf = none) (distinct : o ≠ buf) :
    ∃ fn, own h r.arrayBufferProto (key "resize") = some (Attributes.data {} (.object fn)) ∧
      let start := fresh r h o buf fn
      let finish := resized start buf fn
      Runs (ecmaDispatch r) start
        (TypedPublic.publicCall r (lit "join") (.object o) [.object buf])
        finish (.ok (.string (lit "undefined"))) ∧
      (finish.objects buf).bind Cell.buffer =
        some (updated (localSlots 2 (some 2)) (zeros 2) 0) := by
  obtain ⟨cb,label,prop,_,entry⟩ := buffers.methods (lit "resize",some 1,.resize) (by decide)
  obtain ⟨join,link,_⟩ := public_join (base := r) (opts := {}) (host := {})
    (policy := none) ins (.object o) [.object buf]
  let start := fresh r h o buf cb
  have same {id : ObjectId} {c : Cell} (found : h.objects id = some c) :
      start.objects id = h.objects id := by
    have a : id ≠ o := by rintro rfl; rw [space] at found; contradiction
    have b : id ≠ buf := by rintro rfl; rw [free] at found; contradiction
    exact (Heap.get_other _ _ _ _ a).trans (Heap.get_other _ _ _ _ b)
  obtain ⟨_,seen,flavor,bare,_⟩ := ins.ordinary
  have desc := link.1
  simp only [own,seen,Option.bind_some,Attributes.data] at desc
  have getter : TemplateAudit.Exact (ecmaDispatch r) start
      (get r.typedArrayProto (key "join")) start (.object join) := by
    apply ProxyAudit.exact_data ((same seen).trans seen) _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,bare,ordinaryBody]
  obtain ⟨_,fnSeen,_⟩ := entry.live
  obtain ⟨_,joinSeen,_⟩ := link.2.live
  have installed := link.2.after (same joinSeen)
  have call : Entry r (enter start r join) cb (.arrayBuffer .resize) label 1 false :=
    entry.after (same fnSeen)
  have body := conditional (o := o) (buf := buf) call
    ((Heap.get_other _ _ _ _ distinct.symm).trans (Heap.get_set ..)) (Heap.get_set ..) distinct
  refine ⟨cb,prop,?_,?_⟩
  · apply Runs.bind_normal getter.run
    apply installed.call_iff.mpr
    exact withContext_restores _ start (resized (enter start r join) buf cb) _ _ _
      (Runs.expose_normal r body)
  · simp only [resized,store,Heap.get_set,Option.bind_some]

end Resize
end Ecma262.Runtime.TypedJoin

module

public import Ecma262.Runtime.BufferResize.Host
public import Ecma262.Runtime.BufferTransfer.Move
public import Ecma262.Runtime.ArrayJoin.Holes

@[expose] public section

namespace Ecma262.Runtime.BufferResize.Transfer
open ReferenceRecords
open WeakConstructors (Entry enter active wrap)
open BufferConstructors (localSlots)
open BufferTransfer (finish)
open BigIntAudit.Width (index index_steps)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o t fn see : ObjectId} {label : JSString}
local notation "dispatch" => ecmaDispatch r

/-- The valueOf method transfers the buffer and returns the new object.
The fallback toString method is the detached getter, which then returns
true. The resulting requested length is 1 and exceeds the limit 0. -/
def receiver (fn see : ObjectId) : Cell :=
  {base := ((Ordinary.create none).put valueOfKey ⟨.data (.object fn) true,true,true⟩).put
      toStringKey ⟨.data (.object see) true,true,true⟩,
   buffer := some (localSlots 0 (some 0))}

def moved (r : Realm) (h : Heap) (o t fn see : ObjectId) : Heap :=
  finish h o t r.arrayBufferProto (receiver fn see) (localSlots 0 (some 0)) [] 0 (some 0)

def empty (fn see : ObjectId) :=
  {receiver fn see with buffer := some (detachedSlots (localSlots 0 (some 0)))}

theorem moved_at : (moved r h o t fn see).objects o = some (empty fn see) :=
  Heap.get_set ..

theorem moved_other {id : ObjectId} (a : id ≠ o) (b : id ≠ t) :
    (moved r h o t fn see).objects id = h.objects id :=
  (Heap.get_other _ _ _ _ a).trans (BufferTransfer.filled_other b)

theorem valueOf (source : BufferTransfer.Intrinsic r h) (entry : Entry r h fn (.arrayBuffer .transfer) label 0 false)
    (found : h.objects o = some (receiver fn see)) (fresh : h.objects t = none) :
    method dispatch fn (.call (.object o) []) h (moved r h o t fn see) (.ok (.object t)) := by
  obtain ⟨f,seen,owner,tag,_,_⟩ := entry.live
  let start := enter h r fn
  have room : BufferConstructors.Limits dispatch start t r.arrayBufferProto 0 (some 0) := by
    refine ⟨by decide,rfl,?_⟩
    intro cap eq
    exact ⟨Nat.zero_le _,rfl⟩
  have copy := BufferTransfer.unchanged (o := o) (t := t) (c := receiver fn see)
    (b := localSlots 0 (some 0)) (xs := []) (source.entered fn) found rfl rfl rfl rfl fresh room
  refine ⟨f,wrap r fn (arrayBufferMethod r .transfer (.object o) []),seen,?_,?_⟩
  · simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
    rfl
  · apply withContext_restores dispatch h (moved r start o t fn see)
    apply Runs.expose_normal
    exact Runs.bind_normal copy .done

theorem observe (entry : Entry r h see (.arrayBuffer .detached) label 0 false)
    (found : h.objects o = some (empty fn see)) :
    method dispatch see (.call (.object o) []) h h (.ok (.boolean true)) := by
  obtain ⟨f,seen,owner,tag,_,_⟩ := entry.live
  refine ⟨f,wrap r see (arrayBufferMethod r .detached (.object o) []),seen,?_,?_⟩
  · simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
    rfl
  · apply withContext_restores dispatch h (enter h r see)
    apply Runs.expose_normal
    exact .step (.read found) .done

theorem converted {name : JSString} (source : BufferTransfer.Intrinsic r h)
    (move : Entry r h fn (.arrayBuffer .transfer) label 0 false)
    (readBack : Entry r h see (.arrayBuffer .detached) name 0 false)
    (found : h.objects o = some (receiver fn see)) (fresh : h.objects t = none) :
    index dispatch r (.object o) h (moved r h o t fn see) (.ok 1) := by
  let z := moved r h o t fn see
  obtain ⟨f,seen,_,_,enabled,_⟩ := move.live
  obtain ⟨g,got,_,tag,can,_⟩ := readBack.live
  have distinct : see ≠ o := by
    intro eq; subst o
    rw [found] at got
    rw [← Option.some.inj got] at tag
    contradiction
  have unchanged : z.objects see = h.objects see := moved_other distinct (readBack.fresh_ne fresh)
  have symbol : method dispatch o (.get (.sym r.options.toPrimitiveSymbol) (.object o))
      h h (.ok .undefined) := by
    apply (ArrayJoin.lookup found rfl rfl
      (by simp [receiver,Ordinary.put,Ordinary.create,toStringKey,valueOfKey]) _).mpr
    exact ⟨rfl,rfl⟩
  have lookup : method dispatch o (.get valueOfKey (.object o)) h h (.ok (.object fn)) := by
    rw [← run_invoke]
    exact (ProxyAudit.exact_data (w := true) (e := true) (b := true) found ⟨rfl,fun _ => rfl⟩
      (by simp [receiver,Ordinary.put,show valueOfKey ≠ toStringKey from by decide +kernel]) _).run
  have now : z.objects o = some (empty fn see) := moved_at
  have next : method dispatch o (.get toStringKey (.object o)) z z (.ok (.object see)) := by
    rw [← run_invoke]
    exact (ProxyAudit.exact_data (w := true) (e := true) (b := true) now ⟨rfl,fun _ => rfl⟩
      (by simp [empty,receiver,Ordinary.put]) _).run
  rw [←index_steps,OperatorsAudit.run_coercion]
  refine .inl ⟨h,.undefined,symbol,?_⟩
  refine .inl ⟨h,.object fn,lookup,?_⟩
  refine .inl ⟨h,f,⟨_,seen,rfl,rfl⟩,?_⟩
  simp only [enabled]
  refine .inl ⟨z,.object t,valueOf source move found fresh,?_⟩
  refine .inl ⟨z,.object see,next,?_⟩
  refine .inl ⟨z,g,⟨_,unchanged.trans got,rfl,rfl⟩,?_⟩
  simp only [can]
  exact .inl ⟨z,.boolean true,observe (readBack.after unchanged) now,rfl,rfl⟩

end Ecma262.Runtime.BufferResize.Transfer

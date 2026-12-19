module

public import Ecma262.Runtime.BufferTransfer.Errors

@[expose] public section

namespace Ecma262.Runtime.BufferTransfer
open BufferConstructors ReferenceRecords StandardObjects
open TemplateAudit (Exact)
open WeakConstructors (Entry enter)
open Memory (Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h m z : Heap} {o t p fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv len : Value} {args : List Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {n i cap : Nat} {limit : Option Nat}
    {keep : Bool} {xs : Bytes} {err : Abrupt}
local notation "dispatch" => ecmaDispatch base opts host policy

/-!
A reentrant ToIndex regression. The source itself supplies the length.
Its valueOf getter is ArrayBuffer.prototype.resize. That getter receives
no arguments, shrinks the source to zero, and returns undefined. The
next conversion candidate is its own toString property, set to the
built-in get ArrayBuffer.prototype.resizable. That call returns true,
so ToIndex returns one. Copying from the pre-conversion block would
expose the old leading byte instead of the required zero.
-/
namespace Reentry
open BufferConstructors.Resize (store updated after_receiver checked_iff)
open WeakConstructors (wrap active)
variable {resize test : ObjectId} {name : JSString}

def old : BufferSlots :=
  {data := some (.localBytes [37,42]),byteLength := 2,maxByteLength := some 2}

def source (resize test : ObjectId) : Cell :=
  {base := ((Ordinary.create none).put valueOfKey ⟨.accessor (some resize) none,false,true⟩).put
    toStringKey ⟨.data (.object test) true,false,true⟩,buffer := some old}

def changed := updated old [37,42] 0

def after (resize test : ObjectId) : Cell :=
  {source resize test with buffer := some changed}

def shrink (h : Heap) (o resize test : ObjectId) :=
  store h o (source resize test) old [37,42] 0

theorem saved (h : Heap) (o resize test : ObjectId) :
    (shrink h o resize test).objects o = some (after resize test) := Heap.get_set ..

theorem shrink_call (found : h.objects o = some (source resize test))
    (entry : Entry r h resize (.arrayBuffer .resize) name 1 false) :
    Runs (ecmaDispatch r) h (call (.object resize) (.object o) [])
      (shrink h o resize test) (.ok .undefined) := by
  apply entry.call_iff.mpr
  let inside := enter h r resize
  have actual : Runs (ecmaDispatch r) inside (resizeArrayBuffer r (.object o) .undefined)
      (shrink inside o resize test) (.ok .undefined) := by
    have known : inside.objects o = some (source resize test) := found
    apply (BufferConstructors.Resize.after_receiver (b := old) (cap := 2) known rfl rfl rfl).mpr
    change Runs _ _ (BufferConstructors.Resize.checked o 0) _ _
    apply (checked_iff (b := old) (xs := [37,42]) (cap := 2) known rfl rfl rfl rfl rfl).mpr
    exact ⟨rfl,rfl⟩
  exact withContext_restores _ h (shrink inside o resize test) _ _ _
    (Runs.expose_normal r actual)

theorem no_symbol (found : h.objects o = some (source resize test)) (s : SymbolId) :
    ReferenceRecords.method (ecmaDispatch r) o (.get (.sym s) (.object o)) h h (.ok .undefined) := by
  refine ⟨_,ordinaryGet o (.sym s) (.object o),found,rfl,?_⟩
  refine .step (.invoke found (body := .done none) ?_ .done) ?_
  · change some (Program.done ((source resize test).base.own (.sym s))) = _
    simp [source,Ordinary.put,Ordinary.create,toStringKey,valueOfKey]
  exact .step (.invoke found (body := .done none) rfl .done) .done

theorem getter (found : h.objects o = some (source resize test))
    (entry : Entry r h resize (.arrayBuffer .resize) name 1 false) :
    ReferenceRecords.method (ecmaDispatch r) o (.get valueOfKey (.object o))
      h (shrink h o resize test) (.ok .undefined) := by
  refine ⟨_,ordinaryGet o valueOfKey (.object o),found,rfl,?_⟩
  refine .step (.invoke found (body := .done (some (⟨.accessor (some resize) none,false,true⟩ : Property)))
    ?_ .done) (shrink_call found entry)
  change some (Program.done ((source resize test).base.own valueOfKey)) = _
  simp [source,Ordinary.put,show valueOfKey ≠ toStringKey by decide]

theorem second (found : h.objects o = some (after resize test)) :
    ReferenceRecords.method (ecmaDispatch r) o (.get toStringKey (.object o)) h h (.ok (.object test)) := by
  rw [← run_invoke]
  exact (ProxyAudit.exact_data (w := true) (e := false) (b := true) found
    ⟨rfl,fun _ => rfl⟩ (by simp [after,source,Ordinary.put]) _).run

theorem test_call (found : h.objects o = some (after resize test))
    (entry : Entry r h test (.arrayBuffer .resizable) name 0 false) :
    ReferenceRecords.method (ecmaDispatch r) test (.call (.object o) []) h h (.ok (.boolean true)) := by
  obtain ⟨f,see,owner,tag,_,_⟩ := entry.live
  have actual : Runs (ecmaDispatch r) (enter h r test)
      (arrayBufferMethod r .resizable (.object o) []) (enter h r test) (.ok (.boolean true)) :=
    (public_state (h := enter h r test) (b := changed) found rfl rfl r []).2.2
  refine ⟨f,wrap r test (arrayBufferMethod r .resizable (.object o) []),see,?_,?_⟩
  · simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
    rfl
  · exact withContext_restores _ h (enter h r test) _ _ _ (Runs.expose_normal r actual)

theorem conversion {name' : JSString} (found : h.objects o = some (source resize test))
    (one : Entry r h resize (.arrayBuffer .resize) name 1 false)
    (two : Entry r h test (.arrayBuffer .resizable) name' 0 false) :
    requested (ecmaDispatch r) r (.object o) old h (shrink h o resize test) (.ok 1) := by
  obtain ⟨f,see,_,tag,_,_⟩ := two.live
  have ne : test ≠ o := by
    intro eq
    rw [eq,found] at see
    cases see
    contradiction
  have entry : Entry r (shrink h o resize test) test (.arrayBuffer .resizable) name' 0 false :=
    two.after (Heap.get_other _ _ _ _ ne)
  obtain ⟨f',live,_,_,enabled,_⟩ := entry.live
  let mid := shrink h o resize test
  refine .inl ⟨h,.undefined,no_symbol found _,?_⟩
  refine .inl ⟨mid,.undefined,getter found one,?_⟩
  refine .inl ⟨mid,.object test,second (saved ..),?_⟩
  refine .inl ⟨mid,f',⟨_,live,rfl,rfl⟩,?_⟩
  simp only [enabled]
  exact .inl ⟨mid,.boolean true,test_call (saved ..) entry,rfl,rfl⟩


def start (h : Heap) (o resize test : ObjectId) := h.set o (source resize test)

def result (r : Realm) (h : Heap) (o t resize test : ObjectId) (keep : Bool) :=
  finish (shrink h o resize test) o t r.arrayBufferProto (after resize test) changed []
    1 (capacity keep changed)

theorem moved {name' : JSString} (found : h.objects o = some (source resize test))
    (one : Entry r h resize (.arrayBuffer .resize) name 1 false)
    (two : Entry r h test (.arrayBuffer .resizable) name' 0 false)
    (ok : Intrinsic r h) (free : h.objects t = none) (keep : Bool) :
    Runs (ecmaDispatch r) h (arrayBufferCopyAndDetach r (.object o) (.object o) keep)
      (result r h o t resize test keep) (.ok t) := by
  obtain ⟨cell,known,tag,proto⟩ := ok
  have ne : r.arrayBufferConstructor ≠ o := by
    intro eq
    rw [eq,found] at known
    cases known
    contradiction
  have fresh : t ≠ o := by rintro rfl; rw [found] at free; contradiction
  let mid := shrink h o resize test
  have valid : Intrinsic r mid :=
    ⟨_,(Heap.get_other _ _ _ _ ne).trans known,tag,proto⟩
  have fits : Limits (ecmaDispatch r) mid t r.arrayBufferProto 1 (capacity keep changed) := by
    refine ⟨by decide,rfl,?_⟩
    intro cap eq
    cases keep with
    | false => contradiction
    | true =>
      change some 2 = some cap at eq
      cases eq
      exact ⟨by decide,rfl⟩
  change run (ecmaDispatch r) _ _ _ _
  rw [run_transfer,BufferTransfer.after_receiver (b := old) found rfl rfl,followed_ok]
  exact ⟨_,_,conversion found one two,BufferTransfer.success (b := changed) (xs := [])
    valid (saved ..) rfl rfl rfl rfl ((Heap.get_other _ _ _ _ fresh).trans free) fits⟩

/-- Execute each public method using real installed functions for both
stages of ToIndex. The result has one zero byte even though the source
began with a nonzero byte. Only transfer keeps the maximum of two. -/
theorem scenario (ins : Record r h false access)
    (space : h.objects o = none) (free : h.objects t = none) (distinct : t ≠ o) (keep : Bool) :
    ∃ resize test,
      own h r.arrayBufferProto (key "resize") = some (Attributes.data {} (.object resize)) ∧
      own h r.arrayBufferProto (key "resizable") = some ⟨.accessor (some test) none,false,true⟩ ∧
      let init := start h o resize test
      let last := result r init o t resize test keep
      Runs (ecmaDispatch r) init (BufferPublic.publicCall r false (label keep) (.object o) [.object o])
        last (.ok (.object t)) ∧
      (last.objects o).bind Cell.buffer = some (detachedSlots changed) ∧
      (last.objects t).bind Cell.buffer = some
        {data := some (.localBytes [0]),byteLength := 1,maxByteLength := if keep then some 2 else none} := by
  obtain ⟨resize,n₁,first,_,one⟩ := ins.methods (lit "resize",some 1,.resize) (by decide)
  obtain ⟨test,n₂,second,_,two⟩ := ins.methods (lit "resizable",none,.resizable) (by decide)
  obtain ⟨fn,link⟩ := BufferTransfer.entry ins keep
  let init := start h o resize test
  have same {id : ObjectId} {d : Cell} (live : h.objects id = some d) :
      init.objects id = h.objects id :=
    Heap.get_other _ _ _ _ (by rintro rfl; rw [space] at live; contradiction)
  obtain ⟨_,seen,flavor,bare,_⟩ := ins.ordinary
  have desc := link.1
  simp only [own,seen,Option.bind_some,Attributes.data] at desc
  have read : Exact (ecmaDispatch r) init (get (proto false r) (.str (label keep))) init (.object fn) := by
    apply ProxyAudit.exact_data ((same seen).trans seen) _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,bare,ordinaryBody]
  obtain ⟨_,ctor,tag,prop⟩ := intrinsic ins
  have known : Intrinsic r (enter init r fn) := ⟨_,(same ctor).trans ctor,tag,prop⟩
  obtain ⟨_,seenResize,_⟩ := one.live
  obtain ⟨_,seenTest,_⟩ := two.live
  obtain ⟨_,seenFn,_⟩ := link.2.live
  have available : init.objects t = none := (Heap.get_other _ _ _ _ distinct).trans free
  have act := moved (h := enter init r fn) (o := o) (t := t) (resize := resize) (test := test)
    (Heap.get_set ..) (one.after (same seenResize)) (two.after (same seenTest)) known available keep
  refine ⟨resize,test,first,second,?_,?_,?_⟩
  · apply Runs.bind_normal read.run
    apply ((link.2.after (same seenFn)).call_iff).mpr
    have call : Runs (ecmaDispatch r) (enter init r fn)
        (arrayBufferMethod r (code keep) (.object o) [.object o])
        (result r (enter init r fn) o t resize test keep) (.ok (.object t)) := by
      change run _ _ _ _ _
      rw [run_method,body_ok]
      exact ⟨_,by rw [← run_transfer]; exact act,rfl⟩
    have step := withContext_restores _ init (result r (enter init r fn) o t resize test keep) (WeakConstructors.active r fn) _ _
      (Runs.expose_normal r call)
    cases keep <;> exact step
  · simp only [result,finish,Heap.get_set,Option.bind_some]
  · simp only [result,finish,Heap.get_other _ _ _ _ distinct,filledHeap,Heap.get_set,Option.bind_some]
    cases keep <;> rfl

end Reentry
end Ecma262.Runtime.BufferTransfer

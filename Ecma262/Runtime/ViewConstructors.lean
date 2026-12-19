module

public import Ecma262.Runtime.ViewConstructorsShared

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
open StandardObjects
open BufferConstructors (localSlots)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {h final : Heap} {o buf opt : ObjectId} {n cap start : Nat}
  {limit : Option Nat} {access : SharedAccess}

theorem Installed.after (installed : Installed r h)
    (same : ∀ i, h.objects i ≠ none → final.objects i = h.objects i) :
    Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [same i (by intro no; rw [no] at found; contradiction)]
    exact found
  obtain ⟨_,live,_⟩ := installed.constructor.live
  refine ⟨installed.constructor.after (same _ (by simp [live])),prop installed.global,
    prop installed.forward,prop installed.backward,prop installed.tag,?_,?_⟩
  · obtain ⟨c,seen,rest⟩ := installed.ordinary
    exact ⟨c,(same _ (by simp [seen])).trans seen,rest⟩
  · intro op
    obtain ⟨fn,label,desc,correct,entry⟩ := installed.methods op
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,label,prop desc,correct,entry.after (same fn (by simp [atFn]))⟩

/-- The two real public constructor invocations starting from the same
realm. The resulting pair can be used directly for property reads,
byte accesses, resizing and detachment. -/
theorem Installed.new_both (installed : Installed r h)
    (arrays : BufferConstructors.Record r h false access)
    (optionValue : h.objects opt = some (BufferConstructors.optionCell cap))
    (fresh : h.objects buf = none) (free : h.objects o = none) (ne : o ≠ buf)
    (fits : n ≤ cap) (small : cap < 2^53) (offset : start ≤ n)
    (width : ∀ k, limit = some k → start + k ≤ n) :
    let after := BufferConstructors.ready h buf r.arrayBufferProto n (some cap)
    let b := localSlots n (some cap)
    let v : DataViewSlots := ⟨buf,start,limit⟩
    let last := ready after o r.dataViewProto v
    Runs (ecmaDispatch r) h (construct r.arrayBufferConstructor (BufferConstructors.arguments n opt))
      after (.ok buf) ∧
    Runs (ecmaDispatch r) after (construct r.dataViewConstructor (arguments buf start limit)) last (.ok o) ∧
    Pair r after last o v (BufferConstructors.filled r.arrayBufferProto b) b := by
  intro after b v last
  have other (i : ObjectId) (diff : i ≠ buf) : after.objects i = h.objects i := by
    simp [after,BufferConstructors.ready,BufferConstructors.staged,Heap.set,diff]
  have more : Installed r after := installed.after (fun i yes => other i (by rintro rfl; exact yes fresh))
  have go := more.pair (b := b) (limit := limit)
    (BufferConstructors.ready_at h buf r.arrayBufferProto n (some cap))
    rfl rfl rfl rfl (Nat.lt_of_le_of_lt fits small) offset width ((other _ ne).trans free)
  refine ⟨arrays.new_resizable optionValue fresh fits small,?_⟩
  cases limit <;> exact go


/-- All element methods and getter functions reject an unbranded
object before converting any arguments or reading any buffer. -/
theorem wrong_brand {δ : Dispatch} {c : Cell} (found : h.objects o = some c)
    (missing : c.dataView = none) (r : Realm) (op : DataViewMethod) (args : List Value) :
    Runs δ h (dataViewMethod r op (.object o) args) h (.error (.fault .typeError)) := by
  cases op <;> refine .step (.read found) ?_ <;>
    simp only [Program.bind,missing] <;> exact .done

theorem Installed.reject_prototype (installed : Installed r h) (fresh : h.objects o = none)
    (op : DataViewMethod) (args : List Value) :
    ∃ fn, own h r.dataViewProto (.str op.name) =
        some (BufferConstructors.memberProperty (arity op) fn) ∧
      Runs (ecmaDispatch r) h (call (.object fn) (.object r.dataViewProto) args)
        (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  obtain ⟨_,seen,_,_,_,missing,_⟩ := installed.ordinary
  obtain ⟨fn,_,desc,_,entry⟩ := installed.methods op
  let inside := WeakConstructors.enter h r fn
  exact ⟨fn,desc,invoke_fault (final := inside) entry fresh
    (wrong_brand (h := inside) seen missing r op args)⟩

end Ecma262.Runtime.ViewConstructors

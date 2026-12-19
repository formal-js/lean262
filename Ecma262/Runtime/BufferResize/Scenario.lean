module

public import Ecma262.Runtime.BufferResize.Transfer

@[expose] public section

namespace Ecma262.Runtime.BufferResize.Transfer
open ReferenceRecords
open WeakConstructors (Entry enter)
open BufferConstructors (localSlots)
open BufferTransfer (Intrinsic)
open BufferPublic (publicCall)
open StandardObjects (own Attributes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o t fn see err : ObjectId} {access : SharedAccess}
local notation "dispatch" => ecmaDispatch r

def failed (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

theorem conversion {label name : JSString} (source : BufferTransfer.Intrinsic r h)
    (move : Entry r h fn (.arrayBuffer .transfer) label 0 false)
    (readBack : Entry r h see (.arrayBuffer .detached) name 0 false)
    (found : h.objects o = some (receiver fn see)) (fresh : h.objects t = none) :
    effect dispatch r (.object o) (.object o) h (moved r h o t fn see)
      (.error (.fault .typeError)) :=
  detached (o := o) (b := detachedSlots (localSlots 0 (some 0)))
    ⟨rfl,localSlots 0 (some 0),0,available_iff.mpr ⟨_,found,rfl⟩,rfl,rfl⟩
    (converted source move readBack found fresh) (available_iff.mpr ⟨_,moved_at,rfl⟩) rfl

/-- Starting with just the installed constructor family and three fresh
identities, install a resizable buffer as its own length argument. Both
conversion methods are intrinsic functions from the same realm. The
result heap contains the transfer target, detached source, and a new
TypeError. -/
theorem scenario (ins : BufferConstructors.Record r h false access)
    (fresh : h.objects o = none) (free : h.objects t = none) (unused : h.objects err = none)
    (toNe : t ≠ o) (eo : err ≠ o) (et : err ≠ t) :
    ∃ fn see, let start := h.set o (receiver fn see)
              let result := moved r start o t fn see
              Runs dispatch start (publicCall r false (lit "resize") (.object o) [.object o])
                (failed r result err) (.error (.thrown (.object err))) := by
  obtain ⟨fn,transfer⟩ := BufferPublic.entry (name := lit "transfer") (arity := 0)
    (op := .transfer) ins (by decide +kernel)
  obtain ⟨see,label,_,_,getter⟩ := ins.methods (lit "detached",none,.detached) (by decide +kernel)
  obtain ⟨resize,link⟩ := BufferPublic.entry (name := lit "resize") (arity := 1)
    (op := .resize) ins (by decide +kernel)
  let start := h.set o (receiver fn see)
  let inside := enter start r resize
  let next := moved r inside o t fn see
  have same {id : ObjectId} {c : Cell} (found : h.objects id = some c) :
      start.objects id = h.objects id := by
    apply Heap.get_other
    intro eq; subst id; rw [fresh] at found; contradiction
  have source : BufferTransfer.Intrinsic r inside := by
    obtain ⟨c,found,rest⟩ := BufferTransfer.intrinsic ins
    exact ⟨c,(same found).trans found,rest⟩
  have read : TemplateAudit.Exact dispatch start (get r.arrayBufferProto (key "resize"))
      start (.object resize) := by
    obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
    have desc := link.1
    simp only [own,found,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data ((same found).trans found) _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  have actual := conversion (o := o) (fn := fn) (see := see) (t := t) source
    (transfer.2.after (Heap.get_other _ _ _ _ (transfer.2.fresh_ne fresh)))
    (getter.after (Heap.get_other _ _ _ _ (getter.fresh_ne fresh))) (Heap.get_set ..)
    ((Heap.get_other _ _ _ _ toNe).trans free)
  have errorFree : next.objects err = none :=
    (moved_other eo et).trans ((Heap.get_other _ _ _ _ eo).trans unused)
  have saved := link.2.after (final := start) (Heap.get_other _ _ _ _ (link.2.fresh_ne fresh))
  refine ⟨fn,see,?_⟩
  apply Runs.bind_normal read.run
  apply (BufferPublic.action saved (recv := .object o) (args := [.object o])
    (algorithm (v := .object o))).mpr
  exact ⟨next,failed r next err,_,actual,⟨err,errorFree,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.BufferResize.Transfer

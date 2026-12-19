module

public import Ecma262.Runtime.BufferTransfer.Reentry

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

open BufferPublic (publicCall Link)

/-- A requested size above the stored maximum fails before looking
up the target prototype or asking for storage. -/
theorem above (found : h.objects o = some c) (slot : c.buffer = some b)
    (data : b.data = some (.localBytes xs)) (openKey : b.detachKey = none)
    (max : b.maxByteLength = some cap) (tooBig : cap < n) :
    Runs δ h (move r o true n) z out ↔ z = h ∧ out = .error (.fault .rangeError) := by
  rw [after_read found slot,ite_eq_right (by simp [openKey,BufferSlots.detached,data])]
  have no : allocateArrayBuffer r r.arrayBufferConstructor n (capacity true b) =
      .raise .rangeError := by
    rw [capacity,ite_eq_left rfl,max]
    exact exceeds r false r.arrayBufferConstructor tooBig
  rw [no]
  exact EnvironmentRecords.finish_iff

/-- A present detach key, even undefined, takes precedence over
the allocation limit. Length conversion still runs first. -/
theorem keyed (ins : Record r h false access)
    (found : h.objects o = some c) (slot : c.buffer = some b)
    (kind : b.isShared = false) (keyed : b.detachKey ≠ none)
    (length : Direct b (argument args 0) n) (keep : Bool) :
    Runs dispatch h (publicCall r false (label keep) (.object o) args) z out ↔
      FaultResult r h .typeError z out := by
  obtain ⟨fn,link⟩ := entry ins keep
  exact raised ins link (fun _ _ =>
    (length.exact (h := enter h r fn) found slot kind).trans
      (blocked (h := enter h r fn) found slot (.inr keyed)))

theorem detached_infinite (ins : Record r h false access)
    (found : h.objects o = some c) (slot : c.buffer = some b) (gone : b.data = none)
    (sign keep : Bool) :
    Runs dispatch h (publicCall r false (label keep) (.object o) [.number (.inf sign)]) z out ↔
      FaultResult r h .rangeError z out := by
  obtain ⟨fn,link⟩ := entry ins keep
  exact raised ins link (fun _ _ => infinite (h := enter h r fn) found slot
    (by simp [BufferSlots.isShared,gone]) sign)

/-- The two installed methods on the same resizable source and
over-limit numeric request. The ordinary default host accepts the
fixed-size allocation. The resizable allocation fails at the cap. -/
theorem contrast (ins : Record r h false access) (found : h.objects o = some c)
    (slot : c.buffer = some b) (data : b.data = some (.localBytes xs))
    (size : b.byteLength = xs.length) (openKey : b.detachKey = none)
    (max : b.maxByteLength = some cap) (tooBig : cap < n) (small : n < 2^53)
    (fresh : h.objects t = none) :
    let args := [Value.number (.ofInt n)]
    Runs (ecmaDispatch r) h (publicCall r false (lit "transfer") (.object o) args)
      (h.set t (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object t))) ∧
    Runs (ecmaDispatch r) h (publicCall r false (lit "transferToFixedLength") (.object o) args)
      (finish h o t r.arrayBufferProto c b xs n none) (.ok (.object t)) := by
  intro args
  obtain ⟨f,link⟩ := entry ins true
  obtain ⟨g,link'⟩ := entry ins false
  have localKind : b.isShared = false := by simp [BufferSlots.isShared,data]
  have direct : Direct b (argument args 0) n := .number _ small
  constructor
  · apply (raised (fault := .rangeError) (args := args) ins link ?_).mpr
    · exact ⟨t,fresh,rfl,rfl⟩
    · intro m answer
      rw [direct.exact (h := enter h r f) found slot localKind,
        above (h := enter h r f) found slot data openKey max tooBig]
  · exact (public_normal ins link' found slot data size direct).mpr
      ⟨openKey,fresh,⟨small,rfl,fun _ impossible => nomatch (show none = some _ from impossible)⟩,rfl⟩

end Ecma262.Runtime.BufferTransfer

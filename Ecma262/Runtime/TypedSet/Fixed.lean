module

public import Ecma262.Runtime.TypedSet.Control

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit Memory
open TypedIndex (slots bounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {dst src buf tmp fn : ObjectId}
    {n i fromIndex atIndex : Nat} {e : Buffer.Element}
    {dc sc backing : Cell} {b : BufferSlots} {before old rest data : Bytes}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem fixed_bounds
    (object : h.objects dst = some dc)
    (view : dc.typedArray = some (fixedTypedArray buf e i n))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) (live : b.detached = false)
    (fit : i + n * e.size ≤ b.byteLength) :
    bounds δ dst h h (.ok ⟨dst,fixedTypedArray buf e i n,some b.byteLength⟩) := by
  apply (TypedIndex.fixed_validate object view buffer slot plain).mpr
  simp only [live,Bool.false_eq_true,ite_false,TypedWitness.outOfBounds,fixedTypedArray,
    Bool.or_eq_true]
  simp [Nat.not_lt.mpr fit,Nat.not_lt.mpr (show i ≤ b.byteLength by omega)]

theorem fixed_pair {base : Heap}
    (target : base.objects dst = some dc)
    (toView : dc.typedArray = some (fixedTypedArray buf e atIndex n))
    (source : base.objects src = some sc)
    (fromView : sc.typedArray = some (fixedTypedArray buf e fromIndex n))
    (buffer : base.objects buf = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) (live : b.detached = false)
    (capacity : atIndex + n * e.size ≤ b.byteLength)
    (enough : fromIndex + n * e.size ≤ b.byteLength) :
    Valid δ base base dst src 0
      ⟨dst,fixedTypedArray buf e atIndex n,some b.byteLength⟩
      ⟨src,fixedTypedArray buf e fromIndex n,some b.byteLength⟩ :=
  ⟨⟨_,fixed_bounds target toView buffer slot plain live capacity,
    fixed_bounds source fromView buffer slot plain live enough⟩,Nat.le_refl _,rfl⟩

/-- A complete execution of the installed method for same-type fixed
views of a common buffer. The byte windows may overlap arbitrarily.
No Number conversions are applied to floating-point contents. -/
theorem public_local {access : SharedAccess}
    (ins : TypedConstructors.Abstract r h)
    (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (arrayCtor : BufferConstructors.Record r h false access)
    (target : h.objects dst = some dc)
    (toView : dc.typedArray = some (fixedTypedArray buf e before.length n))
    (source : h.objects src = some sc)
    (fromView : sc.typedArray = some (fixedTypedArray buf e fromIndex n))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (bytes : b.data = some (.localBytes (before ++ old ++ rest)))
    (size : b.byteLength = (before ++ old ++ rest).length)
    (len : old.length = n * e.size)
    (enough : fromIndex + n * e.size ≤ b.byteLength)
    (fresh : h.objects tmp = none)
    (limits : BufferConstructors.Limits dispatch (WeakConstructors.enter h r fn)
      tmp r.arrayBufferProto (n*e.size) none) :
    let payload := DataBlocks.slice (before ++ old ++ rest) fromIndex (n*e.size)
    ∃ final, Runs dispatch h (TypedPublic.publicCall r (lit "set") (.object dst) [.object src])
      final (.ok .undefined) ∧
      final.objects buf = some (Uint8Audit.update backing b (before ++ payload ++ rest)) ∧
      (∀ j, j ≠ buf → j ≠ tmp → final.objects j = h.objects j) ∧
      final.memoryEvents = h.memoryEvents ∧ final.contexts = h.contexts := by
  intro payload
  let stage := WeakConstructors.enter h r fn
  have plain : b.growable = false := by simp [BufferSlots.growable,BufferSlots.isShared,bytes]
  have live : b.detached = false := by simp [BufferSlots.detached,bytes]
  have capacity : before.length + n*e.size ≤ b.byteLength := by
    rw [size,List.length_append,List.length_append,len];omega
  have checks := fixed_pair (δ := dispatch) (base := stage) target toView source fromView
    buffer slot plain live capacity enough
  have available : Available dispatch r stage tmp (n*e.size) := by
    refine ⟨?_,fresh,limits⟩
    exact Runs.bind_normal (arrayCtor.prototype (initial := initial) (opts := opts)
      (host := host) (policy := policy) stage.contexts) .done
  have room : fromIndex + n*e.size ≤ (before ++ old ++ rest).length := by rwa [←size]
  have pos : before.length = typedPosition (fixedTypedArray buf e before.length n) 0 := by
    simp [typedPosition,fixedTypedArray]
  obtain ⟨last,copy,written,frame,noEvents⟩ := overlap_local checks rfl rfl rfl buffer slot
    bytes room pos len available
  have ok := from_typed (h := stage) (m := stage) (offset := .undefined) (n := .finite 0)
    target toView (by exact ⟨rfl,rfl⟩) (by exact ⟨rfl,rfl⟩) source fromView copy
  exact ⟨_,public_success ins (recv := .object dst) (args := [.object src]) link ok,
    written,frame,noEvents,rfl⟩

end Ecma262.Runtime.TypedSet

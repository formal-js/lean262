module

public import Ecma262.Runtime.ViewConstructorsProperties
public import Ecma262.Runtime.BufferConstructors.Resize

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open BufferConstructors Memory
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {xs : Bytes} {cap : Nat}

theorem Properties.inRange (properties : Properties δ h o v (some n))
    (low : v.byteOffset ≤ n)
    (high : ∀ k, v.byteLength = some k → v.byteOffset + k ≤ n) :
    Runs δ h (get o (key "buffer")) h (.ok (.object v.buffer)) ∧
    Runs δ h (get o (key "byteLength")) h (.ok (number (v.byteLength.getD (n - v.byteOffset)))) ∧
    Runs δ h (get o (key "byteOffset")) h (.ok (number v.byteOffset)) := by
  obtain ⟨off,len⟩ := visible ⟨o,v,some n⟩ (n := n) rfl ⟨n,rfl,low,high⟩
  unfold Properties at properties
  dsimp only at properties
  rw [off,len] at properties
  exact properties

/-- A published view and an ordinary backing store on a heap where
the original prototype methods can still be looked up. -/
structure Pair (r : Realm) (initial h : Heap) (o : ObjectId) (v : DataViewSlots)
    (c : Cell) (b : BufferSlots) : Prop where
  installed : Installed r initial
  frame : Intact r initial h
  live : h.objects o = some (filled r.dataViewProto v)
  found : h.objects v.buffer = some c
  slot : c.buffer = some b
  plain : c.callable = false

theorem Installed.pair (installed : Installed r h) (found : h.objects buf = some c)
    (slot : c.buffer = some b) (plain : c.callable = false) (simple : b.growable = false)
    (attached : b.detached = false) (bound : b.byteLength < 2^53) (fits : start ≤ b.byteLength)
    (valid : ∀ k, limit = some k → start + k ≤ b.byteLength) (free : h.objects o = none) :
    let v : DataViewSlots := ⟨buf,start,size b start limit⟩
    let after := ready h o r.dataViewProto v
    Runs (ecmaDispatch r) h (construct r.dataViewConstructor (arguments buf start limit)) after (.ok o) ∧
    Pair r h after o v c b := by
  intro v after
  exact ⟨installed.new found slot simple attached bound fits valid free,installed,
    .allocated installed free v,fresh_at ..,
    (keeps h o _ v free buf (by simp [found])).trans found,slot,plain⟩

theorem Pair.distinct (pair : Pair r h mid o v c b) : o ≠ v.buffer := by
  intro eq
  have found := pair.found
  rw [← eq,pair.live] at found
  have slot := pair.slot
  rw [← Option.some.inj found] at slot
  contradiction

theorem Pair.update (pair : Pair r h mid o v c b) (next : BufferSlots) :
    let replacement := {c with buffer := some next}
    Pair r h (mid.set v.buffer replacement) o v replacement next :=
  ⟨pair.installed,pair.frame.replaced pair.installed pair.found pair.slot pair.plain _,
    (Heap.get_other _ _ _ _ pair.distinct).trans pair.live,Heap.get_set ..,rfl,pair.plain⟩

theorem Pair.properties (pair : Pair r h mid o v c b) (plain : b.growable = false) :
    Properties (ecmaDispatch r) mid o v (cache b) :=
  pair.installed.properties pair.frame pair.live pair.found pair.slot plain

/-- A resize changes the visible length without touching the view.
An out-of-bounds view can become valid again after another resize. -/
theorem Pair.resize (pair : Pair r h mid o v c b) (bytes : b.data = some (.localBytes xs))
    (size : b.byteLength = xs.length) (limit : b.maxByteLength = some cap)
    (small : n < 2^53) (fits : n ≤ cap) :
    let last := Resize.store mid v.buffer c b xs n
    let updated := Resize.updated b xs n
    Runs (ecmaDispatch r) mid (resizeArrayBuffer r (.object v.buffer) (number n)) last (.ok .undefined) ∧
    Pair r h last o v {c with buffer := some updated} updated ∧
    Properties (ecmaDispatch r) last o v (some n) := by
  intro last updated
  have after := pair.update updated
  refine ⟨?_,after,after.properties rfl⟩
  apply (Resize.standard_iff pair.found pair.slot bytes size limit small rfl).mpr
  rw [ite_eq_left ⟨fits,rfl⟩]
  exact ⟨rfl,rfl⟩

/-- Detachment preserves the view's reference to the buffer. The
visible offset and length become zero even for nonzero stored slots. -/
theorem Pair.detach (pair : Pair r h mid o v c b) (localKind : b.isShared = false) :
    let updated := detachedSlots b
    let last := mid.set v.buffer {c with buffer := some updated}
    Runs (ecmaDispatch r) mid (detachArrayBuffer v.buffer b.detachKey) last (.ok ()) ∧
    Pair r h last o v {c with buffer := some updated} updated ∧
    Properties (ecmaDispatch r) last o v none := by
  intro updated last
  have after := pair.update updated
  refine ⟨?_,after,after.properties rfl⟩
  apply (BufferConstructors.detach_iff pair.found pair.slot localKind b.detachKey).mpr
  rw [ite_eq_left (by cases b.detachKey <;> simp [detachKeyMatches,Value.sameValue])]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ViewConstructors

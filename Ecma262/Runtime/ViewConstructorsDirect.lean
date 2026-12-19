module

public import Ecma262.Runtime.ViewConstructorsAccess

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing
open WeakConstructors (enter)
open BufferConstructors (numeric read_slots)

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def number (n : Nat) := Value.number (Number.ofInt n)
def request : Option Nat → Value
  | none => .undefined
  | some k => number k

def arguments (buf : ObjectId) (offset : Nat) (length : Option Nat) : List Value :=
  [.object buf, number offset,request length]

def size (b : BufferSlots) (offset : Nat) : Option Nat → Option Nat
  | some k => some k
  | none => if b.fixed then some (b.byteLength - offset) else none

def ready (h : Heap) (o p : ObjectId) (v : DataViewSlots) :=
  (h.set o (empty p)).set o (filled p v)

theorem fresh_at (h : Heap) (o p : ObjectId) (v : DataViewSlots) :
    (ready h o p v).objects o = some (filled p v) := Heap.get_set ..

theorem keeps (h : Heap) (o p : ObjectId) (v : DataViewSlots) (fresh : h.objects o = none)
    (id : ObjectId) (old : h.objects id ≠ none) : (ready h o p v).objects id = h.objects id := by
  have ne : id ≠ o := by rintro rfl; exact old fresh
  simp [ready,Heap.set,ne]

theorem hasSlots (found : h.objects buf = some c) (slot : c.buffer = some b) :
    Runs δ h (bufferSlots buf) h (.ok b) := by
  refine .step (.read found) ?_
  simp only [Program.bind,slot]
  exact .step .resolve .done

theorem plain_length (found : h.objects buf = some c) (slot : c.buffer = some b)
    (plain : b.growable = false) (attached : b.detached = false) :
    Runs δ h (arrayBufferByteLength buf order) h (.ok b.byteLength) := by
  unfold arrayBufferByteLength
  apply Runs.bind_normal (hasSlots found slot)
  rw [plain,ite_eq_right (by decide),attached]
  exact .done

theorem selected_numeric (bound : b.byteLength < 2^53)
    (valid : ∀ k, limit = some k → start + k ≤ b.byteLength) :
    Selected δ r (request limit) b.fixed start b.byteLength h h (size b start limit) := by
  cases limit with
  | none => exact ⟨rfl,rfl⟩
  | some k =>
    have fits := valid k rfl
    exact ⟨k,numeric r (by omega : k < 2^53),fits,rfl⟩

theorem Installed.new (installed : Installed r h) (found : h.objects buf = some c)
    (slot : c.buffer = some b) (plain : b.growable = false) (attached : b.detached = false)
    (bound : b.byteLength < 2^53) (fits : start ≤ b.byteLength)
    (valid : ∀ k, limit = some k → start + k ≤ b.byteLength) (free : h.objects o = none) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct r.dataViewConstructor (arguments buf start limit))
      (ready h o r.dataViewProto ⟨buf,start,size b start limit⟩) (.ok o) := by
  let inside := enter h r r.dataViewConstructor
  let v : DataViewSlots := ⟨buf,start,size b start limit⟩
  let after := inside.set o (empty r.dataViewProto)
  have distinct : buf ≠ o := by rintro rfl; rw [found] at free; contradiction
  have stable : after.objects buf = some c := (Heap.get_other _ _ _ _ distinct).trans found
  apply installed.created (target := none) |>.mpr
  refine ⟨ready inside o r.dataViewProto v,r.dataViewProto,v,?_,rfl⟩
  refine ⟨c,inside,inside,inside,inside,after,b,b.byteLength,b,b.byteLength,rfl,found,?_,
    numeric r (n := start) (by omega),hasSlots (h := inside) found slot,attached,
    plain_length (h := inside) found slot plain attached,fits,
    selected_numeric bound valid,installed.direct,free,hasSlots stable slot,attached,
    plain_length stable slot plain attached,fits,?_,rfl⟩
  · simp [slot]
  · cases limit with
    | none => exact fun no => (no rfl).elim
    | some k => exact fun _ => ⟨k,rfl,valid _ rfl⟩

theorem detached_failure (found : h.objects buf = some c) (slot : c.buffer = some b)
    (off : b.detached = true) (r : Realm) (nt : ObjectId) (small : start < 2^53) (limit : Option Nat) :
    Runs δ h (dataViewConstructor r (some nt) (arguments buf start limit)) h (.error (.fault .typeError)) := by
  rw [factor]
  apply Runs.bind_normal (show Runs δ h (requireObject (.object buf)) h (.ok buf) from .done)
  apply (CollectionKeys.Methods.read_at found).mpr
  simp only [slot,Option.isSome_some,ite_true]
  apply Runs.bind_normal (numeric r small)
  unfold afterOffset
  apply Runs.bind_normal (hasSlots found slot)
  rw [off]
  exact .done

theorem range_failure (found : h.objects buf = some c) (slot : c.buffer = some b)
    (plain : b.growable = false) (attached : b.detached = false)
    (r : Realm) (nt : ObjectId) (small : start < 2^53) (limit : Option Nat)
    (bad : b.byteLength < start ∨ ∃ k, limit = some k ∧ k < 2^53 ∧ b.byteLength < start + k) :
    Runs δ h (dataViewConstructor r (some nt) (arguments buf start limit)) h (.error (.fault .rangeError)) := by
  rw [factor]
  apply Runs.bind_normal (show Runs δ h (requireObject (.object buf)) h (.ok buf) from .done)
  apply (CollectionKeys.Methods.read_at found).mpr
  simp only [slot,Option.isSome_some,ite_true]
  apply Runs.bind_normal (numeric r small)
  unfold afterOffset
  apply Runs.bind_normal (hasSlots found slot)
  rw [attached,ite_eq_right (by decide)]
  apply Runs.bind_normal (plain_length found slot plain attached)
  unfold afterFirst
  split
  · exact .done
  rename_i fits
  obtain ⟨k,rfl,size,over⟩ := bad.resolve_left fits
  apply Runs.bind_abrupt
  unfold select
  rw [ite_eq_right (by intro no; cases no)]
  apply Runs.bind_normal (numeric r size)
  rw [ite_eq_left over]
  exact .done

end Ecma262.Runtime.ViewConstructors

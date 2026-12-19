module

public import Ecma262.Runtime.BufferConstructors.Resize
public import Ecma262.Runtime.BufferConstructors.Growth

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open WeakConstructors (enter Entry)
open Sharing StandardObjects

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {shared : Bool} {access : SharedAccess} {initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {v : Value} {optionId : ObjectId}

def optionCell (cap : Nat) : Cell :=
  {base := (Ordinary.create none).put (key "maxByteLength")
    (Attributes.data {} (.number (Number.ofInt cap)))}

theorem read_limit (found : h.objects optionId = some (optionCell cap))
    (small : cap < 2^53) (r : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (getArrayBufferMaxByteLengthOption r (.object optionId)) h (.ok (some cap)) := by
  let k := key "maxByteLength"
  have lookup : Runs (ecmaDispatch initial opts host policy) h
      (get optionId k) h (.ok (.number (Number.ofInt cap))) := by
    refine .step (.invoke found (body := ordinaryGet optionId k (.object optionId)) rfl ?_) .done
    refine .step (.invoke found (body := .done ((optionCell cap).base.own k)) rfl .done) ?_
    rw [show (optionCell cap).base.own k = some (Attributes.data {} (.number (Number.ofInt cap)))
      from by simp [optionCell,Ordinary.put,k]]
    exact .done
  rw [object_option]
  apply Runs.bind_normal lookup
  unfold maximum
  rw [ite_eq_right (by intro bad; cases bad),Grow.index_number _ small]
  exact .done

def arguments (n : Nat) (optionId : ObjectId) : List Value :=
  [.number (Number.ofInt n),.object optionId]

theorem numeric (r : Realm) (small : n < 2^53) :
    Runs δ h (interpret (toIndex r.options (.number (Number.ofInt n)))) h (.ok n) := by
  rw [Grow.index_number _ small]
  exact .done

theorem with_option (found : h.objects optionId = some (optionCell cap))
    (small : n < 2^53) (upper : cap < 2^53)
    (action : Runs (ecmaDispatch initial opts host policy) h
      (allocate r shared nt n (some cap)) final out) :
    Runs (ecmaDispatch initial opts host policy) h
      (arrayBufferConstructor r shared (some nt) (arguments n optionId)) final out := by
  unfold arrayBufferConstructor
  apply Runs.bind_normal (numeric r small)
  exact Runs.bind_normal (read_limit found upper r) action

theorem Record.tooLong (installed : Record r h shared access)
    (found : h.objects optionId = some (optionCell cap)) (fresh : h.objects o = none)
    (small : n < 2^53) (bad : cap < n) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct (ctor shared r) (arguments n optionId))
      (h.set o (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object o))) := by
  apply installed.fault (nt := none) (final := enter h r (ctor shared r))
    (err := .rangeError) fresh
  apply with_option (h := enter h r (ctor shared r)) found small (Nat.lt_trans bad small)
  rw [exceeds _ _ _ bad]
  exact .done

/-- Standard hooks in these four successful executions. For arbitrary
host allocation choices use local_iff, fixed_iff, growable_iff. -/
theorem Record.new_fixed (installed : Record r h false access)
    (fresh : h.objects o = none) (small : n < 2^53) :
    Runs (ecmaDispatch r) h (construct r.arrayBufferConstructor [.number (Number.ofInt n)])
      (ready h o r.arrayBufferProto n none) (.ok o) := by
  let start := enter h r r.arrayBufferConstructor
  apply installed.constructed (nt := none) (args := [.number (Number.ofInt n)])
    (final := ready start o r.arrayBufferProto n none)
  exact steps.mpr ⟨start,start,n,none,numeric r small,.done,
    local_success (limit := none) installed.direct fresh ⟨small,rfl,by intros; contradiction⟩⟩

theorem Record.new_resizable (installed : Record r h false access)
    (found : h.objects optionId = some (optionCell cap)) (fresh : h.objects o = none)
    (fits : n ≤ cap) (upper : cap < 2^53) :
    Runs (ecmaDispatch r) h (construct r.arrayBufferConstructor (arguments n optionId))
      (ready h o r.arrayBufferProto n (some cap)) (.ok o) := by
  let start := enter h r r.arrayBufferConstructor
  apply installed.constructed (nt := none) (args := arguments n optionId)
    (final := ready start o r.arrayBufferProto n (some cap))
  have small := Nat.lt_of_le_of_lt fits upper
  apply with_option (h := start) found small upper
  exact local_success installed.direct fresh ⟨small,rfl,fun k eq => by cases eq; exact ⟨fits,rfl⟩⟩

theorem Record.new_shared (installed : Record r h true access)
    (fresh : h.objects o = none) (small : n < 2^53) (unused : h.sharedBlocks d = none) :
    Runs (ecmaDispatch r) h (construct r.sharedArrayBufferConstructor [.number (Number.ofInt n)])
      (fixedReady h o r.sharedArrayBufferProto d n) (.ok o) := by
  let start := enter h r r.sharedArrayBufferConstructor
  apply installed.constructed (nt := none) (args := [.number (Number.ofInt n)])
    (final := fixedReady start o r.sharedArrayBufferProto d n)
  exact steps.mpr ⟨start,start,n,none,numeric r small,.done,
    fixed_iff.mpr ⟨start,r.sharedArrayBufferProto,d,installed.direct,fresh,rfl,unused,rfl⟩⟩

theorem Record.new_growable (installed : Record r h true access)
    (found : h.objects optionId = some (optionCell cap)) (fresh : h.objects o = none)
    (fits : n ≤ cap) (upper : cap < 2^53) (unused : h.sharedBlocks d = none)
    (other : h.sharedBlocks i = none) (ne : i ≠ d) :
    Runs (ecmaDispatch r) h (construct r.sharedArrayBufferConstructor (arguments n optionId))
      (Allocation.ready (ecmaDispatch r) h o r.sharedArrayBufferProto d cap i n) (.ok o) := by
  let start := enter h r r.sharedArrayBufferConstructor
  apply installed.constructed (nt := none) (args := arguments n optionId)
    (final := Allocation.ready (ecmaDispatch r) start o r.sharedArrayBufferProto d cap i n)
  apply with_option (h := start) found (Nat.lt_of_le_of_lt fits upper) upper
  exact Allocation.success fits installed.direct fresh rfl unused rfl other ne

end Ecma262.Runtime.BufferConstructors

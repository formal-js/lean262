import Ecma262.Runtime.BufferGrowth
import Checks.BufferHook

namespace Checks.BufferGrowth
open Ecma262 Runtime Runtime.BufferGrowth Runtime.BufferPublic
open Runtime.BufferConstructors (Record)
open Sharing Sharing.Grow
open WeakConstructors (enter)
open Checks.ArrayBuffer (sharedCell)
open ReferenceRecords (run)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h final : Heap} {args : List Value} {o err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {access : SharedAccess}
  {i d : Nat} {msg : Payload}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The prototype object has no such slot, regardless of the
argument supplied. Failure precedes any coercion or host action. -/
theorem prototype (ins : Record r h true access) (free : h.objects err = none) :
    Runs dispatch h (publicCall r true (lit "grow") (.object r.sharedArrayBufferProto) args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨f,l⟩ := entry ins listed
  obtain ⟨c,found,_,_,_,absent,_⟩ := ins.ordinary
  have bad : check (enter h r f) (.object r.sharedArrayBufferProto) = some (.error .typeError) := by
    rw [check,show (enter h r f).objects r.sharedArrayBufferProto = some c from found]
    simp [absent]
  apply (observed_error ins l).mpr
  exact ⟨enter h r f,(enter h r f).set err (errorCell (r.errorProto (.native .typeError))),
    .fault .typeError,effect_err.mpr (.inl ⟨bad,rfl,rfl⟩),⟨err,free,rfl,rfl⟩,rfl⟩

/-- An abrupt ToIndex creates no length-read event, even when a hook
would have handled every request. -/
theorem bigint (ins : Record r h true access) (found : h.objects o = some (sharedCell d i))
    (free : h.objects err = none) (z : Int) :
    Runs dispatch h (publicCall r true (lit "grow") (.object o) [.bigint z])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨f,l⟩ := entry ins listed
  have good : check (enter h r f) (.object o) = some (.ok o) := by
    rw [check,show (enter h r f).objects o = some (sharedCell d i) from found]; rfl
  have convert : BigIntAudit.Width.index dispatch r (.bigint z) (enter h r f) (enter h r f)
      (.error (.fault .typeError)) := by
    rw [← BigIntAudit.Width.index_steps]
    exact Runs.done
  apply (observed_error ins l).mpr
  exact ⟨enter h r f,(enter h r f).set err (errorCell (r.errorProto (.native .typeError))),
    .fault .typeError,effect_err.mpr (.inr ⟨_,good,.inl convert⟩),⟨err,free,rfl,rfl⟩,rfl⟩

theorem handled (ins : Record r h true access) (found : h.objects o = some (sharedCell d i))
    (empty : h.memoryEvents = []) :
    let m : MemoryEntry := ⟨.write ⟨i,0,8⟩ .sc true (encodeLength 1 true),[]⟩
    Runs (ecmaDispatch initial opts (Checks.BufferHook.sharedHost i) policy) h
      (publicCall r true (lit "grow") (.object o) [.number Number.one])
      {h with memoryEvents := [m],growthCalls := ⟨i,1,0,1,some 0⟩ :: h.growthCalls}
      (.ok .undefined) := by
  intro m
  obtain ⟨f,l⟩ := entry ins listed
  rw [public_iff ins l,ArrayPublic.observe,← algorithm]
  let caller := enter h r f
  let δ := ecmaDispatch initial opts (Checks.BufferHook.sharedHost i) policy
  refine ⟨{caller with memoryEvents := [m],growthCalls := ⟨i,1,0,1,some 0⟩ :: h.growthCalls},?_,rfl⟩
  exact Checks.BufferHook.handled_growth (h := caller) δ r found empty

/-- Concrete local candidate for a contested exchange. The initial
observation of 0 is replaced with 2. The second attempt compares against
2 and reserves one byte. The final RMW is the only local modification.
A joint execution must still justify the observed update by another agent. -/
theorem retry_success (ins : Record r h true access) (found : h.objects o = some (sharedCell d i)) :
    let q : Request := ⟨i,3,4,true⟩
    let observed := q.read (q.read h 0) 2
    Runs (ecmaDispatch initial opts {} policy) h
      (publicCall r true (lit "grow") (.object o) [.number (.ofInt 3)])
      (q.swap observed 2) (.ok .undefined) := by
  intro q observed
  obtain ⟨f,l⟩ := entry ins listed
  have good : check h (.object o) = some (.ok o) := by rw [check,found]; rfl
  let start := enter h r f
  let read := q.read (q.read start 0) 2
  apply (observed_ok ins l).mpr
  refine ⟨rfl,o,start,3,q.swap read 2,good,?_,by decide,?_,rfl⟩
  · rw [← BigIntAudit.Width.index_steps]
    change Runs _ _ (interpret (toIndex _ (.number (Number.ofInt (3:Nat))))) _ _
    rw [index_number _ (by decide : 3 < 2^53)]
    exact .done
  · rw [default_choice rfl]
    refine ⟨i,4,⟨sharedCell d i,_,8,found,rfl,rfl,rfl,by decide⟩,?_⟩
    apply retry_iff.mp
    exact ⟨0,by decide,.more (.retry (k := 2) (by decide : 0 < 3) (by decide : 3 ≤ 4) rfl (by decide)
      (by decide)) (by decide) (.stop (.installed (by decide : 2 < 3) (by decide : 3 ≤ 4) rfl))⟩

/-- The failed compare-exchange never rolls back the two read events.
The new observation makes the retry throw a materialized RangeError. -/
theorem overtaken (ins : Record r h true access) (found : h.objects o = some (sharedCell d i))
    (free : h.objects err = none) :
    let q : Request := ⟨i,1,4,true⟩
    let observed := q.read (q.read h 0) 2
    Runs (ecmaDispatch initial opts {} policy) h
      (publicCall r true (lit "grow") (.object o) [.number Number.one])
      (observed.set err (errorCell (r.errorProto (.native .rangeError))))
      (.error (.thrown (.object err))) := by
  intro q observed
  obtain ⟨f,l⟩ := entry ins listed
  let caller := enter h r f
  let δ := ecmaDispatch initial opts {} policy
  let after := q.read (q.read caller 0) 2
  apply (observed_error ins l).mpr
  refine ⟨after,after.set err (errorCell (r.errorProto (.native .rangeError))),
    .fault .rangeError,?_,⟨err,free,rfl,rfl⟩,rfl⟩
  rw [← algorithm]
  exact Checks.ArrayBuffer.shared_growth_race (h := caller) r δ d i found


/-- A deliberately nonstandard slot replacement, used solely to distinguish
the order of reads in the operational semantics. This is not a claim that
a JavaScript program can resize the maximum of a shared buffer. -/
private def replaceSlots (d i : Nat) : Host where
  growBuffer := fun obj _ => do
    write obj (sharedCell d i)
    return false

private def larger (d i : Nat) : Cell :=
  {base := Ordinary.create none,
   buffer := some {data := some (.shared d 8),
                   byteLengthBlock := some (.shared i 8),maxByteLength := some 8}}

theorem post_hook (found : h.objects o = some (larger d i)) (r : Realm) :
    let q : Request := ⟨i,5,4,true⟩
    let changed := h.set o (sharedCell d i)
    let δ := ecmaDispatch initial opts (replaceSlots d i) policy
    effect δ r (.object o) (.number (Number.ofInt 5)) h (q.read changed 3)
      (.error (.fault .rangeError)) := by
  intro q changed δ
  rw [steps,check,found]
  have indexed : BigIntAudit.Width.index δ r (.number (Number.ofInt 5)) h h (.ok 5) := by
    erw [number (n := 5) (by decide)]
    exact ⟨rfl,rfl⟩
  refine .inl ⟨_,_,indexed,.inl ⟨changed,false,
    hook_fallback.mpr (.step (.write found) .done),?_⟩⟩
  refine ⟨i,4,⟨sharedCell d i,_,8,Heap.get_set ..,rfl,rfl,rfl,by decide⟩,?_⟩
  exact retry_iff.mp ⟨3,by decide,.abrupt
    (.invalid (by decide : 5 ≠ 3) (.inr (by decide : 4 < 5)))⟩

private def rejectSecond : Host where
  canAllocate := fun _ n _ => n == 3

/-- The first request for three bytes succeeds, then a racing writer
brings the length to two. The allocator refuses the new one-byte delta.
There is no modifying event by the losing caller. -/
theorem second_reservation (ins : Record r h true access) (found : h.objects o = some (sharedCell d i))
    (free : h.objects err = none) :
    let q : Request := ⟨i,3,4,true⟩
    let observed := q.read (q.read h 0) 2
    Runs (ecmaDispatch initial opts rejectSecond policy) h
      (publicCall r true (lit "grow") (.object o) [.number (.ofInt 3)])
      (observed.set err (errorCell (r.errorProto (.native .rangeError))))
      (.error (.thrown (.object err))) := by
  intro q observed
  obtain ⟨f,l⟩ := entry ins listed
  let m := enter h r f
  let after := q.read (q.read m 0) 2
  apply (observed_error ins l).mpr
  refine ⟨after,after.set err (errorCell (r.errorProto (.native .rangeError))),
    .fault .rangeError,?_,⟨err,free,rfl,rfl⟩,rfl⟩
  rw [steps,check,show (enter h r f).objects o = some (sharedCell d i) from found]
  have indexed : BigIntAudit.Width.index (ecmaDispatch initial opts rejectSecond policy)
      r (.number (.ofInt 3)) m m (.ok 3) := by
    erw [number (n := 3) (by decide)]
    exact ⟨rfl,rfl⟩
  refine .inl ⟨m,3,indexed,?_⟩
  rw [default_choice rfl]
  refine ⟨i,4,⟨sharedCell d i,_,8,found,rfl,rfl,rfl,by decide⟩,?_⟩
  exact retry_iff.mp ⟨0,by decide,.more (.retry (k := 2) (by decide : 0 < 3) (by decide : 3 ≤ 4)
    rfl (by decide) (by decide)) (by decide)
    (.abrupt (.failed (by decide : 2 < 3) (by decide : 3 ≤ 4) rfl))⟩

end Checks.BufferGrowth

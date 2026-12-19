module

public import Ecma262.Runtime.BufferGrowth.Live

@[expose] public section

namespace Ecma262.Runtime.BufferGrowth
open ReferenceRecords
open WeakConstructors (enter)
open BufferPublic (Link publicCall receiver)
open BufferConstructors (Record)
open Sharing Sharing.Grow
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h startHeap mid base final : Heap} {δ : Dispatch} {args : List Value}
  {o fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {access : SharedAccess}
  {c : Cell} {i len n cap size k : Nat} {b : BufferSlots} {msg : Payload} {req : Request}
local notation "dispatch" => ecmaDispatch initial opts host policy

open BufferHook (slots completion)
variable {after : Heap} {e : Abrupt} {little : Bool}

/-- Only the handled completion requires an actual update. Other host
exceptions except for an unconditional RangeError require a feasible
observation during the call. The joint memory-execution predicate checks
the associated cut in memory order (including other agents' updates). -/
def mark (h after : Heap) (block n : Nat) (atEvent : Option Nat) :=
  {after with growthCalls := ⟨block,n,h.memoryEvents.length,after.memoryEvents.length,atEvent⟩ ::
    after.growthCalls}

def permitted (o : ObjectId) (n : Nat) (h : Heap) (block : Nat) :=
  ∃ b cap, slots h o = some b ∧ b.byteLengthBlock = some (.shared block 8) ∧
    b.maxByteLength = some cap ∧ n ≤ cap

def update (little : Bool) (o : ObjectId) (n : Nat) (h after final : Heap) :=
  ∃ block i m, permitted o n h block ∧ h.memoryEvents.length ≤ i ∧
    after.memoryEvents[i]? = some m ∧ GrowthCall.installs block (encodeLength n little) m ∧
    final = mark h after block n (some i)

def refusal (o : ObjectId) (n : Nat) (h after : Heap) (e : Abrupt) (final : Heap) :=
  (e = .fault .rangeError ∧ final = after) ∨
  (∃ block, permitted o n h block ∧ (∀ v, e ≠ .returned v) ∧ final = mark h after block n none)

def decision (little : Bool) (o : ObjectId) (n : Nat) (h after : Heap) :
    Outcome Bool → Heap → Prop
  | .ok true => update little o n h after
  | .ok false => fun final => final = after
  | .error e => refusal o n h after e

theorem decision_iff :
    BufferHook.Grow little o n h after out final ↔ decision little o n h after out final := by
  constructor
  · intro g
    cases g with
    | fallback => rfl
    | rangeError => exact .inl ⟨rfl,rfl⟩
    | @observed b block cap res idx slot data maximum fits kind witness =>
      have p : permitted o n h block := ⟨b,cap,slot,data,maximum,fits⟩
      cases idx with
      | none =>
        rcases kind with yes|⟨a,rfl,ok⟩
        · exact False.elim (witness yes)
        · exact .inr ⟨_,p,by rintro v rfl; exact ok,rfl⟩
      | some i =>
        obtain ⟨rfl,first,m,seen,installed⟩ := witness
        exact ⟨_,_,_,p,first,seen,installed,rfl⟩
  · cases out with
    | ok handled =>
      cases handled
      · rintro rfl; exact .fallback
      · rintro ⟨block,i,m,⟨b,limit,slot,data,maximum,fits⟩,first,seen,installed,rfl⟩
        exact .observed (index := some i) slot data maximum fits (.inl rfl)
          ⟨rfl,first,m,seen,installed⟩
    | error e =>
      rintro (⟨rfl,rfl⟩|⟨block,⟨b,limit,slot,data,maximum,fits⟩,no,rfl⟩)
      · exact .rangeError
      · have ok : completion (.error e) := by
          cases e with
          | returned v => exact False.elim (no v rfl)
          | _ => trivial
        exact .observed (index := none) slot data maximum fits (.inr ⟨_,rfl,ok⟩)
          (by simp)

def hook (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Bool :=
  fun h final out => ∃ after, Runs δ h (δ.host.growBuffer o n) after out ∧
    decision δ.host.agent.littleEndian o n h after out final

theorem run_hook : run δ (hostGrowSharedArrayBuffer o n) = hook δ o n := by
  funext h final out
  simp only [run,BufferHook.grow_iff,hook,decision_iff]

theorem hook_fallback :
    hook δ o n h final (.ok false) ↔ Runs δ h (δ.host.growBuffer o n) final (.ok false) := by
  simp [hook,decision]

theorem no_premature_success (slot : slots h o = some b) (limit : b.maxByteLength = some cap)
    (large : cap < n) (go : hook δ o n h final out) :
    out = .ok false ∨ out = .error (.fault .rangeError) := by
  rw [← run_hook] at go
  exact BufferHook.grow_too_large go slot limit large

end Ecma262.Runtime.BufferGrowth

module

public import Ecma262.Runtime.AtomicsAudit.Public

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory
variable {mode : Mode} {w : TypedWitness} {dest : Destination} {d : Option Nat}
  {e a b timeout : Value} {t : Number} {pos : Nat}

/-- The waitable grammar of ValidateIntegerTypedArray. Unsigned variants,
including Uint32Array and BigUint64Array, are specifically excluded. -/
theorem waitable :
    Runs δ h (validateIntegerTypedArray a true) final (.ok w) ↔
    Runs δ h (validateTypedArray a .unordered) final (.ok w) ∧
    (w.view.element = .i32 ∨ w.view.element = .i64) := by
  unfold validateIntegerTypedArray
  constructor
  · intro run
    obtain ⟨_,view,checked,more⟩ := normal run
    cases t : view.view.element <;> rw [t] at more <;> first
      | (cases more <;> exact ⟨checked,.inl t⟩)
      | (cases more; exact ⟨checked,.inr t⟩)
  · rintro ⟨checked,ok⟩
    apply Runs.bind_normal checked
    rcases ok with t|t <;> rw [t] <;> exact .done

theorem access :
    Runs δ h (validateAtomicAccess r w a) final (.ok pos) ↔
      ∃ i, Runs δ h (interpret (toIndex r.options a)) final (.ok i) ∧ i < w.length ∧
        pos = typedPosition w.view i := by
  unfold validateAtomicAccess
  constructor
  · intro run
    obtain ⟨_,i,coerce,next⟩ := normal run
    split at next
    · cases next
    · rename_i bound
      cases next
      exact ⟨i,coerce,Nat.lt_of_not_le bound,rfl⟩
  · rintro ⟨i,conv,small,rfl⟩
    apply Runs.bind_normal conv
    rw [ite_eq_right (Nat.not_le_of_lt small)]
    exact .done

def method : Mode → Method
  | .sync => .wait
  | .«async» => .waitAsync

theorem waiting (mode : Mode) (r : Realm) (args : List Value) :
    program r args (method mode) = doWait r mode (argument args 0) (argument args 1)
      (argument args 2) (argument args 3) := by cases mode <;> rfl

/-- Ordered conversions up to the AgentCanSuspend test. Each potentially
reentrant step is run on the heap left by the previous conversion. -/
def Converted (δ : Dispatch) (r : Realm) (args : List Value) (start stop : Heap)
    (w : TypedWitness) (pos : Nat) (e : Value) (t : Number) :=
  ∃ h₁ h₂ h₃ h₄ buf,
    Runs δ start (validateIntegerTypedArray (argument args 0) true) h₁ (.ok w) ∧
    Runs δ h₁ (bufferSlots w.view.buffer) h₂ (.ok buf) ∧ buf.isShared = true ∧
    Runs δ h₂ (validateAtomicAccess r w (argument args 1)) h₃ (.ok pos) ∧
    Runs δ h₃ (AtomicWait.expected r w.view.element (argument args 2)) h₄ (.ok e) ∧
    Runs δ h₄ (interpret (toNumber r.options (argument args 3))) stop (.ok t)

def Witness (δ : Dispatch) (r : Realm) (args : List Value) (mode : Mode)
    (start stop : Heap) (k : Waiters.Key) (dest : Destination) (t : Number)
    (expected seen : Value) :=
  ∃ mid w pos buf h₁ block capacity h₂ h₃ raw,
    Converted δ r args start mid w pos expected t ∧
    (mode = .sync → δ.host.agentCanSuspend = true) ∧
    Runs δ mid (bufferSlots w.view.buffer) h₁ (.ok buf) ∧
    buf.data = some (.shared block capacity) ∧
    Waiters.getWaiterList block capacity pos = some k ∧
    Runs δ h₁ (AtomicWait.newDestination r mode) h₂ (.ok dest) ∧
    Executes δ h₂ (.waiter (.enter k)) h₃ (.ok ()) ∧
    Runs δ h₃ (getValueFromBuffer w.view.buffer pos w.view.element true .sc) stop (.ok raw) ∧
    seen = typedValue raw

theorem denied (converted : Converted δ r args h mid w pos e t)
    (disabled : δ.host.agentCanSuspend = false) :
    Runs δ h (atomicWait r args) mid (.error (.fault .typeError)) := by
  obtain ⟨_,_,_,_,_,check,buf,shared,index,expected,timeout⟩ := converted
  unfold atomicWait doWait
  apply Runs.bind_normal check
  apply Runs.bind_normal buf
  simp only [shared,ite_true]
  apply Runs.bind_normal index
  apply Runs.bind_normal expected
  apply Runs.bind_normal timeout
  refine .step .agentCanSuspend ?_
  rw [disabled]
  exact .done

theorem needed {α} {state : Option α} {x : α} (run : Runs δ h (required state) final (.ok x)) :
    final = h ∧ state = some x := by
  obtain ⟨rfl,_,found,eq⟩ := effect (HostLayer.issue_iff.mp run)
  cases eq
  exact ⟨rfl,found⟩

theorem impossible {α} {x : α} (run : Runs δ h (required none) final (.ok x)) : False := by
  cases (needed run).2

theorem can_suspend {p : Program Value} :
    Runs δ h (if mode = .sync then do
      unless ← agentCanSuspend do return ← .raise .typeError
      p
    else p) final (.ok v) ↔
      (mode = .sync → δ.host.agentCanSuspend = true) ∧ Runs δ h p final (.ok v) := by
  split
  · rename_i sync
    constructor
    · intro run
      obtain ⟨_,b,step,tail⟩ := normal run
      obtain ⟨rfl,eq⟩ := effect (HostLayer.issue_iff.mp step)
      cases eq
      split at tail
      · exact ⟨fun _ => by assumption,tail⟩
      · cases tail
    · rintro ⟨guard,run⟩
      refine .step .agentCanSuspend ?_
      rw [guard sync]
      exact run
  · simp [*]

theorem witness_iff :
    Runs δ h (program r args (method mode)) final (.ok v) ↔
      ∃ mid k dest t expected seen, Witness δ r args mode h mid k dest t expected seen ∧
        Runs δ mid (AtomicWait.waitInSection r k dest (AtomicWait.realTimeout t) expected seen)
          final (.ok v) := by
  rw [waiting,doWait]
  constructor
  · intro run
    obtain ⟨_,w,check,run⟩ := normal run
    obtain ⟨_,buf,bufs,run⟩ := normal run
    split at run
    case isFalse => cases run
    rename_i shared
    obtain ⟨_,pos,index,run⟩ := normal run
    obtain ⟨_,e,expected,run⟩ := normal run
    obtain ⟨mid,t,timeout,run⟩ := normal run
    have converted : Converted δ r args h mid w pos e t :=
      ⟨_,_,_,_,_,check,bufs,shared,index,expected,timeout⟩
    dsimp only at run
    obtain ⟨guard,run⟩ := can_suspend.mp run
    obtain ⟨_,_,slot,run⟩ := normal run
    split at run
    case h_2 => exact (impossible run).elim
    rename_i block capacity data
    obtain ⟨_,key,resolve,post⟩ := normal run
    obtain ⟨rfl,list⟩ := needed resolve
    obtain ⟨_,_,destination,following⟩ := normal post
    obtain ⟨_,_,enter,more⟩ := normal following
    obtain ⟨_,_,read,sectionRun⟩ := normal more
    exact ⟨_,_,_,_,_,_,⟨_,_,_,_,_,block,capacity,_,_,_,converted,guard,slot,data,list,
      destination,HostLayer.issue_iff.mp enter,read,rfl⟩,sectionRun⟩
  · rintro ⟨mid,k,dest,t,e,_,⟨_,_,_,_,_,_,_,_,_,_,converted,guard,
      slot,data,list,destination,enter,read,rfl⟩,sectionRun⟩
    obtain ⟨_,_,_,_,_,check,buf,shared,index,expected,timeout⟩ := converted
    apply Runs.bind_normal check
    apply Runs.bind_normal buf
    simp only [shared,ite_true]
    apply Runs.bind_normal index
    apply Runs.bind_normal expected
    apply Runs.bind_normal timeout
    apply can_suspend.mpr
    refine ⟨guard,?_⟩
    apply Runs.bind_normal slot
    rw [data]
    simp only [list]
    exact .step .resolve (destination.bind_normal (.step enter (read.bind_normal sectionRun)))
end Ecma262.Runtime.AtomicsAudit

module

public import Ecma262.Runtime.ArrayFrom.Close
public import Ecma262.Runtime.ArrayCallbacks.Scan

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open OperatorsAudit (followed_assoc)
open ArrayCallbacks (name run_name)
open ArgumentAudit (stepValue run_take)

structure Source where
  realm : Realm
  array : ObjectId
  it : IteratorRecord
  mapper : Value
  thisArg : Value

abbrev Advance := Nat ⊕ Value

def cycle (a : Source) (i : Nat) : Program Advance := do
  if i ≥ 2^53 - 1 then
    let err ← thrownValue a.realm (.fault .typeError)
    return ← a.it.close a.realm (.error (.thrown err))
  let k ← indexKey i
  let some v ← a.it.takeValue a.realm | do
    set a.array lengthKey (.number (Number.ofInt i)) true
    return .inr (.object a.array)
  a.it.onAbrupt a.realm <| exposeThrow a.realm do
    let mapped ← arrayFromMap a.mapper a.thisArg v i
    createDataPropertyOrThrow a.array k mapped
  return .inl (i+1)

def put (δ : Dispatch) (a : Source) (k : Key) (v : Value) (i : Nat) : Effect Unit :=
  followed (mapped δ a.mapper a.thisArg v i) (define δ a.array k)

/-- At the safe-integer limit, close without asking for a further next
value. On ordinary exhaustion the final length Set is outside the scope
of the abrupt-close operation, as is IteratorStepValue itself. -/
def turn (δ : Dispatch) (a : Source) (i : Nat) : Effect Advance :=
  if i ≥ 2^53 - 1 then
    followed (allocate (errorCell (a.realm.errorProto (.native .typeError)))) fun fresh =>
      close δ a.realm a.it (.thrown (.object fresh))
  else
    followed (name i) fun k =>
    followed (stepValue δ a.realm a.it) fun
      | none => followed (finish δ a.array i) fun result => success (.inr result)
      | some v =>
        followed (guarded δ a.realm a.it (put δ a k v i)) fun _ => success (.inl (i+1))

variable {a : Source}

theorem run_cycle : run δ (cycle a i) = turn δ a i := by
  rw [cycle,turn]
  split
  · simp only [thrownValue,Bind.bind,pure,run_bind,run_done,run_alloc,run_close,
      followed_assoc,followed_success]
  · have small : i < 2^53 := by omega
    simp only [Bind.bind,run_bind,run_name small,run_take]
    apply congrArg (followed _)
    funext k
    apply congrArg (followed _)
    funext item
    cases item
    · simp only [set,finish,Bind.bind,pure,Program.bind_assoc,run_bind,run_invoke,followed_assoc]
      apply congrArg (followed _)
      funext yes
      cases yes <;> simp [run_raise,run_done,followed_failure,followed_success]
    · simp only [pure,run_bind,run_done,run_guard,run_map,run_define,put]

inductive Drain (δ : Dispatch) (a : Source) :
    Heap → Nat → Heap → Outcome Value → Prop where
  | done {h final : Heap} {i : Nat} {v : Value}
      (stop : turn δ a i h final (.ok (.inr v))) : Drain δ a h i final (.ok v)
  | failed {h final : Heap} {i : Nat}
      (bad : turn δ a i h final (.error e)) : Drain δ a h i final (.error e)
  | advance {h mid final : Heap} {i next : Nat}
      (step : turn δ a i h mid (.ok (.inl next)))
      (rest : Drain δ a mid next final out) : Drain δ a h i final out

theorem repeat_iff :
    Runs δ h (Program.repeatFrom i (cycle a)) final out ↔ Drain δ a h i final out := by
  rw [Conventions.repeat_iff]
  have transfer {i h final out} : Runs δ h (cycle a i) final out ↔ turn δ a i h final out := by
    rw [← run_cycle]; rfl
  constructor
  · exact EnvironmentRecords.iterate (Drain δ a)
      (fun act => .done (transfer.mp act)) (fun act => .failed (transfer.mp act))
      (fun act => .advance (transfer.mp act))
  · intro drain
    induction drain with
    | done act => exact .stop (transfer.mpr act)
    | failed act => exact .abrupt (transfer.mpr act)
    | advance act _ ih => exact .more (transfer.mpr act) ih

def iterable (δ : Dispatch) (a : Source) : Effect Value :=
  fun h => Drain δ a h 0

theorem run_iterable :
    run δ (arrayFromIterator r t it mapper thisArg) = iterable δ ⟨r,t,it,mapper,thisArg⟩ := by
  funext h final out
  exact propext (repeat_iff (a := ⟨r,t,it,mapper,thisArg⟩) (i := 0))

end Ecma262.Runtime.ArrayFrom

module

public import Ecma262.Runtime.ObjectGrouping.Base

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open ArgumentAudit (sync run_sync stepValue run_take)
open ArrayFrom (guarded guarded_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {it : IteratorRecord}
  {items cb v : Value} {i : Nat} {gs result : Groups Key} {next : Nat × Groups Key}
  {e : Abrupt}

abbrev State := Nat × Groups Key
abbrev Step := State ⊕ Groups Key

/-- The key-producing callback always receives undefined and the actual
index. ToPropertyKey runs on its result in the resulting heap. -/
def classify (δ : Dispatch) (r : Realm) (cb v : Value) (i : Nat) : Effect Key :=
  followed (dispatchCall δ cb .undefined [v,.number (.ofInt i)]) (convert δ r)

def turn (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (s : State) : Effect Step :=
  if s.1 ≥ 2^53-1 then IteratorAbrupt.Fresh δ r it .typeError
  else followed (stepValue δ r it) fun
    | none => success (.inr s.2)
    | some v => followed (guarded δ r it (classify δ r cb v s.1)) fun k =>
        success (.inl (s.1+1,addToGroup k v s.2))

theorem run_turn (s : State) :
    run δ (groupByStep r it cb (propertyKey r) s) = turn δ r it cb s := by
  obtain ⟨i,gs⟩ := s
  by_cases full : i ≥ 2^53-1
  · rw [turn,ite_eq_left full]
    funext h f out
    exact propext (IteratorAbrupt.overflow full cb (propertyKey r) gs)
  simp only [turn,groupByStep,full,ite_false,Bind.bind,run_bind,run_take]
  apply congrArg (followed _)
  funext item
  cases item <;> simp only [pure,run_done,run_bind,run_guard,run_call,ReflectAudit.key_step,classify]

/-- The callback check precedes any access to the iterator. -/
def groups (δ : Dispatch) (r : Realm) (items cb : Value) : Effect (Groups Key) :=
  followed (SubstitutionAudit.require items) fun _ =>
  followed (slot Cell.callable cb) fun yes =>
    if yes then followed (sync δ r items) fun it => collect (turn δ r it cb) (0,[])
    else ReferenceRecords.failure .typeError

theorem run_groups :
    run δ (groupBy r items cb (propertyKey r)) = groups δ r items cb := by
  simp only [groupBy,groups,Bind.bind,run_bind,SubstitutionAudit.run_require,run_callable]
  apply congrArg (followed _)
  funext _
  apply congrArg (followed _)
  funext yes
  cases yes
  · exact run_raise _
  · simp only [↓reduceIte,run_bind,run_sync]
    apply congrArg (followed _)
    funext it
    exact run_collect _ run_turn

theorem next_iff :
    turn δ r it cb (i,gs) h final (.ok (.inl next)) ↔
      i < 2^53-1 ∧ ∃ m v z value k,
        stepValue δ r it h m (.ok (some v)) ∧
        dispatchCall δ cb .undefined [v,.number (.ofInt i)] m z (.ok value) ∧
        convert δ r value z final (.ok k) ∧ next = (i+1,addToGroup k v gs) := by
  by_cases full : i ≥ 2^53-1
  · simp [turn,full,IteratorAbrupt.Fresh,show ¬ i < 2^53-1 by omega]
  rw [turn,ite_eq_right full,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · cases work.2
    · obtain ⟨_,k,act,rfl,eq⟩ := followed_ok.mp work
      cases eq
      obtain ⟨_,_,call,key⟩ := followed_ok.mp (guarded_ok.mp act)
      exact ⟨by omega,_,_,_,_,_,take,call,key,rfl⟩
  · rintro ⟨_,_,v,_,_,k,take,call,key,rfl⟩
    exact ⟨_,some v,take,.inl ⟨_,k,guarded_ok.mpr (.inl ⟨_,_,call,key⟩),rfl,rfl⟩⟩

theorem done_iff :
    turn δ r it cb (i,gs) h final (.ok (.inr result)) ↔
      i < 2^53-1 ∧ stepValue δ r it h final (.ok none) ∧ result = gs := by
  by_cases full : i ≥ 2^53-1
  · simp [turn,full,IteratorAbrupt.Fresh,show ¬ i < 2^53-1 by omega]
  rw [turn,ite_eq_right full,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · obtain ⟨rfl,eq⟩ := work; cases eq
      exact ⟨by omega,take,rfl⟩
    · obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp work; cases eq
  · rintro ⟨_,take,rfl⟩
    exact ⟨_,none,take,rfl,rfl⟩

/-- Failure of IteratorStepValue propagates without a close. Exactly the
two operations following a successful yield are guarded. -/
theorem failed_iff (room : i < 2^53-1) :
    turn δ r it cb (i,gs) h final (.error e) ↔
      stepValue δ r it h final (.error e) ∨ ∃ m v,
        stepValue δ r it h m (.ok (some v)) ∧
        guarded δ r it (classify δ r cb v i) m final (.error e) := by
  rw [turn,ite_eq_right (Nat.not_le_of_lt room),followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · cases work.2
    · exact ⟨_,_,take,by simpa [followed_error,success] using work⟩
  · rintro ⟨_,v,take,bad⟩
    exact ⟨_,some v,take,.inr ⟨_,bad,rfl⟩⟩

theorem classify_error :
    classify δ r cb v i h final (.error e) ↔
      dispatchCall δ cb .undefined [v,.number (.ofInt i)] h final (.error e) ∨
      ∃ m raw, dispatchCall δ cb .undefined [v,.number (.ofInt i)] h m (.ok raw) ∧
        convert δ r raw m final (.error e) := followed_error

end Ecma262.Runtime.ObjectGrouping

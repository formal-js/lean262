module

public import Ecma262.Runtime.IteratorVisitAudit.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ArgumentAudit (stepValue run_take)
open ObjectGrouping (run_guard)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def foldPlan : Plan Value (Value × Number) where
  pack acc i := (acc,i)
  args acc v i := [acc,v,.number i]
  decide _ _ ans := .inl ans
  exhaust acc := acc

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {supplied : Option Value}
  {recv cb acc last v : Value} {h f : Heap} {n : Nat} {log : List (Value × Value)}

private def reduceTurn (r : Realm) (it : IteratorRecord) (cb : Value)
    (state : Value × Number) : Program ((Value × Number) ⊕ Value) := do
  let (acc,index) := state
  let some v ← it.takeValue r | return .inr acc
  let ans ← it.onAbrupt r (call cb .undefined [acc,v,.number index])
  return .inl (ans,index.add .one)

private theorem run_reduceTurn (a : Value) (n : Nat) :
    run δ (reduceTurn r it cb (foldPlan.pack a (counter n))) =
      foldPlan.round δ r it cb a n := by
  simp only [reduceTurn,Plan.round,foldPlan,Bind.bind,pure,run_bind,run_take]
  apply congrArg (followed _)
  funext result
  cases result <;> simp only [run_bind,run_guard,run_call,run_done,counter_succ]

/-- Only the omitted argument consumes an iterator value to seed the
fold. An explicit undefined is an ordinary supplied initial value. -/
def seed (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Option Value → Effect (Value × Nat)
  | some v => success (v,0)
  | none => followed (stepValue δ r it) fun
    | some x => success (x,1)
    | none => ReferenceRecords.failure .typeError

def reduce (δ : Dispatch) (r : Realm) (recv cb : Value) (supplied : Option Value) : Effect Value :=
  followed (start δ r recv cb) fun it =>
  followed (seed δ r it supplied) fun pair =>
  foldPlan.walk δ r it cb pair.1 pair.2

theorem run_reduce : run δ (IteratorFn.reduce r recv cb supplied) =
    reduce δ r recv cb supplied := by
  simp only [IteratorFn.reduce,reduce,Bind.bind,pure,run_bind,run_start]
  apply congrArg (followed _)
  funext record
  cases supplied with
  | some x =>
    rw [seed,run_bind,run_done,followed_success,followed_success]
    change run δ (Program.repeatFrom (x,.zero) (reduceTurn r record cb)) = _
    rw [← Plan.run_walk run_reduceTurn]
    simp only [foldPlan,counter_zero]
  | none =>
    rw [seed,run_bind,run_take,CallAudit.followed_assoc]
    apply congrArg (followed _)
    funext result
    cases result with
    | none => rw [run_bind,run_raise,followed_failure,followed_failure]
    | some x =>
      rw [run_bind,run_done,followed_success,followed_success]
      change run δ (Program.repeatFrom (x,.one) (reduceTurn r record cb)) = _
      rw [← Plan.run_walk run_reduceTurn]
      simp only [foldPlan,counter_one]

theorem seed_ok :
    seed δ r it supplied h f (.ok (acc,n)) ↔
      (supplied = some acc ∧ n = 0 ∧ f = h) ∨
      (supplied = none ∧ n = 1 ∧ stepValue δ r it h f (.ok (some acc))) := by
  cases supplied with
  | some a => simp [seed,success]; grind
  | none =>
    rw [seed,followed_ok]
    constructor
    · rintro ⟨_,_|x,act,rest⟩
      · cases rest.2
      · obtain ⟨rfl,eq⟩ := rest
        cases eq; exact .inr ⟨rfl,rfl,act⟩
    · rintro (⟨eq,_⟩|⟨_,rfl,act⟩)
      · contradiction
      · exact ⟨_,_,act,rfl,rfl⟩

theorem seed_error :
    seed δ r it supplied h f (.error e) ↔ supplied = none ∧
      (stepValue δ r it h f (.error e) ∨
       (stepValue δ r it h f (.ok none) ∧ e = .fault .typeError)) := by
  cases supplied with
  | some a => simp [seed,success]
  | none =>
    rw [seed,followed_error,eq_self,true_and]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,_|x,act,rfl,eq⟩
      · exact ⟨act,Except.error.inj eq⟩
      · cases eq
    · rintro ⟨act,rfl⟩; exact ⟨_,_,act,rfl,rfl⟩

/-- The last callback answer becomes the accumulator. When the suffix
has no visits, the current accumulator persists unchanged. -/
theorem last_answer (pre : foldPlan.Prefix δ r it cb acc n h f log last) :
    last = (log.getLast?.map Prod.snd).getD acc := by
  induction pre with
  | nil => rfl
  | @cons a i start mid x y next finish rest final first _ ih =>
    obtain ⟨_,_,_,eq⟩ := first
    change (Sum.inl y : Value ⊕ Value) = .inl next at eq
    cases eq
    cases rest <;> exact ih

theorem fold_ok :
    foldPlan.walk δ r it cb acc n h f (.ok v) ↔
      ∃ mid log, foldPlan.Prefix δ r it cb acc n h mid log v ∧
        stepValue δ r it mid f (.ok none) ∧ v = (log.getLast?.map Prod.snd).getD acc := by
  constructor
  · rintro ⟨_,_,_,pre,stop⟩
    rcases stop with ⟨done,eq⟩|⟨_,_,_,_,_,_,eq,_⟩
    · subst v; exact ⟨_,_,pre,done,last_answer pre⟩
    · contradiction
  · rintro ⟨_,_,pre,done,_⟩
    exact ⟨_,_,_,pre,.inl ⟨done,rfl⟩⟩

theorem fold_error :
    foldPlan.walk δ r it cb acc n h f (.error e) ↔
      ∃ mid log a, foldPlan.Prefix δ r it cb acc n h mid log a ∧
       (stepValue δ r it mid f (.error e) ∨
        ∃ got v, stepValue δ r it mid got (.ok (some v)) ∧
          ArrayFrom.guarded δ r it (dispatchCall δ cb .undefined
            [a,v,.number (counter (n+log.length))]) got f (.error e)) := by
  constructor
  · rintro ⟨_,_,_,pre,stop⟩
    refine ⟨_,_,_,pre,?_⟩
    rcases stop with done|⟨_,_,take,failed|⟨_,_,_,_,eq,_⟩⟩
    · exact .inl done
    · obtain ⟨_,_,_,_,_,act,pub,cleanup,eq⟩ := failed
      rw [←run_cleanup (r := r)] at cleanup
      exact .inr ⟨_,_,take,ArrayFrom.guarded_error.mpr ⟨_,_,_,_,act,pub,_,cleanup,eq⟩⟩
    · contradiction
  · rintro ⟨_,_,_,pre,last⟩
    refine ⟨_,_,_,pre,?_⟩
    rcases last with bad|⟨_,_,take,bad⟩
    · exact .inl bad
    · obtain ⟨_,_,_,_,act,pub,_,closed,eq⟩ := ArrayFrom.guarded_error.mp bad
      change run δ (ZipAudit.closing r it) _ _ _ at closed
      rw [run_cleanup] at closed
      exact .inr ⟨_,_,take,.inl ⟨_,_,_,_,_,act,pub,closed,eq⟩⟩

end Ecma262.Runtime.IteratorVisitAudit

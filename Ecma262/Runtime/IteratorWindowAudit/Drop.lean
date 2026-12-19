module

public import Ecma262.Runtime.IteratorWindowAudit.Take
public import Ecma262.Runtime.IteratorWindowAudit.Fill

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
open LazyFn (Yield)
open ObjectGrouping (Drain collect run_collect)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {q : Count}
    {h z : Heap} {n : Nat} {v : Value} {out : Outcome Yield}

def discard (δ : Dispatch) (r : Realm) (it : IteratorRecord) (k : Number) :
    Effect (Number ⊕ Yield) :=
  if Number.zero.lessThan k == some true then
    followed (stepObject δ r it) fun
      | none => success (.inr none)
      | some _ => success (.inl (k.subtract .one))
  else followed (stepValue δ r it) fun
    | none => success (.inr none)
    | some v => success (.inr (some (v,.drop it k)))

private theorem run_object : run δ (do Program.endWith (← it.step r).2) = stepObject δ r it := by
  simp only [Bind.bind,run_bind,run_step,reply,followed_inspect]
  exact inspect_end _

theorem run_drop {k : Number} :
    run δ (lazyStep r (.drop it k)) = collect (discard δ r it) k := by
  unfold lazyStep LazyFn.drop
  apply run_collect
  intro left
  simp only [discard,Bind.bind]
  split
  · have seen := run_object (δ := δ) (r := r) (it := it)
    simp only [Bind.bind] at seen
    rw [←Program.bind_assoc,run_bind,seen]
    congr 1; funext obj
    cases obj <;> exact run_done _
  · rw [run_bind,ArgumentAudit.run_take]
    congr 1; funext value
    cases value <;> exact run_done _

/-- IteratorStep skips the value getter entirely. After the counter
reaches zero all later resumptions use IteratorStepValue. -/
theorem drop_more (valid : q.safe) (positive : q ≠ .finite 0) :
    run δ (lazyStep r (.drop it q.number)) = followed (stepObject δ r it) fun
      | none => success none
      | some _ => run δ (lazyStep r (.drop it q.pred.number)) := by
  rw [run_drop,unfold_collect,discard,ite_eq_left ((Count.positive valid).mpr positive),
    Count.dec valid positive,followed_assoc]
  congr 1; funext item
  cases item <;> simp only [followed_success,run_drop]

theorem drop_zero :
    run δ (lazyStep r (.drop it Number.zero)) = followed (stepValue δ r it) fun
      | none => success none
      | some v => success (some (v,.drop it Number.zero)) := by
  rw [run_drop,unfold_collect,discard,ite_eq_right (by decide +kernel),followed_assoc]
  congr 1; funext item
  cases item <;> simp only [followed_success]

inductive Skipped (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Nat → Heap → Heap → Prop
  | zero {h : Heap} : Skipped δ r it 0 h h
  | succ {n : Nat} {h m z : Heap} {o : ObjectId}
      (first : stepObject δ r it h m (.ok (some o))) (rest : Skipped δ r it n m z) :
      Skipped δ r it (n+1) h z

theorem drop_yield (small : n < 2^53) {state : LazyState} :
    Runs δ h (lazyStep r (.drop it (Count.number (.finite n)))) z (.ok (some (v,state))) ↔
      state = .drop it .zero ∧ ∃ m, Skipped δ r it n h m ∧ stepValue δ r it m z (.ok (some v)) := by
  induction n generalizing h with
  | zero =>
    change run δ _ _ _ _ ↔ _
    rw [show Count.number (.finite 0) = .zero by decide +kernel,drop_zero,followed_ok]
    constructor
    · rintro ⟨_,_|u,got,rest⟩
      · cases rest.2
      obtain ⟨rfl,eq⟩ := rest
      cases eq
      exact ⟨rfl,_,.zero,got⟩
    · rintro ⟨rfl,_,skipped,got⟩
      cases skipped
      exact ⟨_,_,got,rfl,rfl⟩
  | succ n ih =>
    change run δ _ _ _ _ ↔ _
    rw [drop_more (q := .finite (n+1)) small (by simp),followed_ok]
    constructor
    · rintro ⟨_,_|o,step,tail⟩
      · cases tail.2
      obtain ⟨eq,_,skip,get⟩ := (ih (by omega)).mp tail
      exact ⟨eq,_,.succ step skip,get⟩
    · rintro ⟨eq,_,skip,get⟩
      cases skip with
      | succ step tail => exact ⟨_,_,step,(ih (by omega)).mpr ⟨eq,_,tail,get⟩⟩

theorem forever : Runs δ h (lazyStep r (.drop it (.inf false))) z out ↔
    ∃ n m, Skipped δ r it n h m ∧
      ((stepObject δ r it m z (.ok none) ∧ out = .ok none) ∨
        ∃ e, stepObject δ r it m z (.error e) ∧ out = .error e) := by
  change run δ _ _ _ _ ↔ _
  constructor
  · rw [run_drop,collect]
    intro result
    generalize eq : (Number.inf false) = x at result
    induction result with
    | done last =>
      subst_vars
      rw [discard,ite_eq_left (by decide +kernel),followed_ok] at last
      obtain ⟨_,_|o,step,rest⟩ := last
      · obtain ⟨rfl,eq⟩ := rest
        cases eq
        exact ⟨_,_,.zero,.inl ⟨step,rfl⟩⟩
      cases rest.2
    | failed bad =>
      subst_vars
      rw [discard,ite_eq_left (by decide +kernel),followed_error] at bad
      rcases bad with step|⟨_,_|_,_,tail⟩
      · exact ⟨_,_,.zero,.inr ⟨_,step,rfl⟩⟩
      all_goals cases tail.2
    | advance first rest ih =>
      subst_vars
      rw [discard,ite_eq_left (by decide +kernel),followed_ok] at first
      obtain ⟨_,_|o,step,tail⟩ := first
      · cases tail.2
      obtain ⟨rfl,eq⟩ := tail
      cases eq
      obtain ⟨_,_,skip,last⟩ := ih rfl
      exact ⟨_,_,.succ step skip,last⟩
  · rintro ⟨_,_,skip,last⟩
    change run δ (lazyStep r (.drop it Count.forever.number)) h z out
    induction skip with
    | zero =>
      rw [drop_more (q := .forever) (by trivial) (by simp)]
      rcases last with ⟨step,rfl⟩|fail
      · exact .inl ⟨_,_,step,rfl,rfl⟩
      · exact .inr fail
    | succ step rest ih =>
      rw [drop_more (q := .forever) (by trivial) (by simp)]
      exact .inl ⟨_,_,step,ih last⟩

end Ecma262.Runtime.IteratorWindowAudit

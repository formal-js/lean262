module

public import Ecma262.Runtime.CollectionAbruptPredicate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder CollectionKeys.Combine

def walk (expect : Bool) (i : Nat) : State :=
  .inl (.walk (if expect then .subset else .disjoint) (.active i) [])

private theorem visit (expect : Bool) (i : Nat) (xs : SetData) :
    requested xs (walk expect i) =
      match next xs (.active i) with
      | (none,_) => .returnFlag true
      | (some (k,_),j) => .has k (fun yes =>
          if yes = expect then .walk (if expect then .subset else .disjoint) j []
          else .flag false) := by
  rcases step : next xs (.active i) with ⟨_|⟨k,a⟩,j⟩ <;>
    cases expect <;> simp only [walk,requested,advance,step,Bool.false_eq_true,ite_false,ite_true]
  all_goals congr 1; funext yes; cases yes <;> rfl

/-- Every preceding Has call received the expected answer. The first
exception is propagated with no cleanup. A failing internal slot check
is also explicit, including after the final mismatched answer. -/
def StopHas (p : Context) (expect : Bool) (h : Heap) (i : Nat) (f : Heap) (e : Abrupt) :=
  Lost p h f e ∨
    ∃ xs k j, Seen p h xs ∧ next xs (.active i) = (some (k,()),j) ∧
      (Runs p.δ h (RequestHas p k) f (.error e) ∨
       ∃ after, Asked p h after k (!expect) ∧ Lost p after f e)

def HasFailure (p : Context) (expect : Bool) (h : Heap) (i : Nat) (f : Heap) (e : Abrupt) :=
  ∃ tests m j, HasPrefix p expect h i tests m j ∧ StopHas p expect m j f e

variable {p : Context} {h m f : Heap} {s t : State} {e : Abrupt}
    {i j : Nat} {expect : Bool}

private theorem has_forward (history : Prefix (Move p) h s m t) (stop : Halt p m t f e)
    (state : s = walk expect i) : HasFailure p expect h i f e := by
  induction history generalizing i with
  | nil =>
    subst_vars
    refine ⟨[],_,_,.nil,?_⟩
    rcases stop with lost|⟨xs,seen,fail⟩
    · exact .inl lost
    rw [visit] at fail
    rcases step : next xs (.active i) with ⟨_|⟨k,⟨⟩⟩,cursor⟩ <;> rw [step] at fail
    · cases fail
    exact .inr ⟨_,_,_,seen,step,.inl fail⟩
  | more move tail ih =>
    subst_vars
    obtain ⟨xs,seen,go⟩ := move
    rw [visit] at go
    rcases step : next xs (.active i) with ⟨_|⟨k,⟨⟩⟩,cursor⟩ <;> rw [step] at go
    · cases go
    obtain ⟨yes,ask,eq⟩ := go
    dsimp only at eq
    by_cases pass : yes = expect
    · rw [ite_eq_left pass] at eq
      obtain ⟨pos,_,rfl,_⟩ := next_hit step
      subst yes
      obtain ⟨_,_,_,hist,endStep⟩ := ih stop (i := pos+1) eq
      exact ⟨_,_,_,.more seen step ask hist,endStep⟩
    · rw [ite_eq_right pass] at eq
      subst_vars
      have fail : yes = !expect := by cases yes <;> cases expect <;> simp_all
      exact ⟨[],_,_,.nil,.inr ⟨_,_,_,seen,step,.inr ⟨_,fail ▸ ask,
        flag_error.mp ⟨_,_,tail,stop⟩⟩⟩⟩

private theorem has_backward {tests : List Probe} (history : HasPrefix p expect h i tests m j)
    (stop : StopHas p expect m j f e) : Interrupted p h (walk expect i) f e := by
  induction history with
  | nil =>
    rw [interrupted_cases]
    rcases stop with lost|⟨xs,k,cursor,seen,step,err|⟨after,ask,lost⟩⟩
    · exact .inl (.inl lost)
    · refine .inl (.inr ⟨_,seen,?_⟩)
      rw [visit,step]
      exact err
    · refine .inr ⟨after,.inl (.flag false),⟨_,seen,?_⟩,flag_error.mpr lost⟩
      rw [visit,step]
      refine ⟨_,ask,?_⟩
      simp
  | more seen step ask _ ih =>
    refine interrupted_cases.mpr (.inr ⟨_,_,⟨_,seen,?_⟩,ih stop⟩)
    rw [visit,step]
    exact ⟨_,ask,by simp [walk]⟩

theorem has_error :
    Interrupted p h (walk expect i) f e ↔ HasFailure p expect h i f e := by
  constructor
  · rintro ⟨_,_,hist,stop⟩
    exact has_forward hist stop rfl
  · rintro ⟨_,_,_,hist,stop⟩
    exact has_backward hist stop

/-- Size rejection in isSubsetOf and isSupersetOf does not invoke either
method and cannot be the source of any exception. At equal sizes
isDisjointFrom uses Has. -/
def PredicateFailure (p : Context) (op : SetOp) (xs : SetData)
    (h f : Heap) (e : Abrupt) : Prop :=
  match op with
  | .disjoint =>
    if p.record.size.ge (size xs) then HasFailure p false h 0 f e else KeysFailure p false h f e
  | .subset => p.record.size.ge (size xs) = true ∧ HasFailure p true h 0 f e
  | .superset => p.record.size.le (size xs) = true ∧ KeysFailure p true h f e
  | _ => False

theorem predicate_error {op : SetOp} {xs : SetData}
    (method : op ∈ [SetOp.disjoint,.subset,.superset]) (seen : Seen p h xs) :
    Interrupted p h (start op xs p.record.size) f e ↔ PredicateFailure p op xs h f e := by
  simp at method
  rcases method with rfl | rfl | rfl
  · cases branch : p.record.size.ge (size xs) <;>
      simp only [start,PredicateFailure,branch,Bool.false_eq_true,ite_false,ite_true]
    · exact start_keys_error (expect := false) seen
    · exact has_error (expect := false)
  · cases branch : p.record.size.ge (size xs) <;>
      simp only [start,PredicateFailure,branch,Bool.false_eq_true,ite_false,ite_true,true_and,false_and]
    · exact iff_false_intro (fun err => not_lost seen (flag_error.mp err))
    · exact has_error (expect := true)
  · cases branch : p.record.size.le (size xs) <;>
      simp only [start,PredicateFailure,branch,Bool.false_eq_true,ite_false,ite_true,true_and,false_and]
    · exact iff_false_intro (fun err => not_lost seen (flag_error.mp err))
    · exact start_keys_error (expect := true) seen

end Ecma262.Runtime.CollectionAbrupt

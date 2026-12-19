module

public import Ecma262.Runtime.IteratorConsumeAudit.Join

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open ObjectGrouping (Drain collect)
open TemplateAudit (concatenate)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

inductive End where
  | done
  | stepFailure (e : Abrupt)
  | fieldFailure (e : Abrupt)

/-- At a field failure the value has been extracted from the iterator,
and the guarded conversion includes the close with the pending throw.
A step failure, even at the value getter, requires no such action. -/
inductive Trace (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    Heap → Heap → List JSString → End → Prop where
  | done (stop : stepValue δ r it h f (.ok none)) : Trace δ r it h f [] .done
  | stepFailure (fail : stepValue δ r it h f (.error e)) : Trace δ r it h f [] (.stepFailure e)
  | fieldFailure (read : stepValue δ r it h m (.ok (some v))) (bad : field δ r it v m f (.error e)) :
      Trace δ r it h f [] (.fieldFailure e)
  | more (read : stepValue δ r it h m (.ok (some v))) (ok : field δ r it v m z (.ok text))
      (next : Trace δ r it z f xs why) : Trace δ r it h f (text::xs) why

/-- The separator belongs *after* a successful step and *before* the
conversion of the extracted value. Even an abrupt execution must fit
the intermediate string formed up to that point. -/
def units (sep : JSString) : Bool → List JSString → End → Units
  | _,[],.done | _,[],.stepFailure _ => []
  | first,[],.fieldFailure _ => before sep first
  | first,x::xs,e => before sep first ++ x.val ++ units sep false xs e

def answer (s : JSString) : End → Outcome Value
  | .done => .ok (.string s)
  | .stepFailure e | .fieldFailure e => .error e

variable {δ : Dispatch} {r : Realm} {h f : Heap} {it : IteratorRecord}
    {sep acc : JSString} {first : Bool} {out : Outcome Value}

theorem render :
    collect (turnJoin δ r it sep) (acc,first) h f out ↔
    ∃ fields why, ∃ s : JSString, Trace δ r it h f fields why ∧
       s.val = acc.val ++ units sep first fields why ∧ out = answer s why := by
  constructor
  · intro go
    unfold collect at go
    generalize eq : (acc,first) = state at go
    induction go generalizing acc first with
    | done stop =>
      cases eq
      rw [turnJoin,followed_ok] at stop
      rcases stop with ⟨_,_|v,read,endStep⟩
      · obtain ⟨rfl,eq⟩ := endStep
        cases eq
        exact ⟨[],.done,acc,.done read,by simp [units],rfl⟩
      · obtain ⟨_,_,_,phase⟩ := followed_ok.mp endStep
        obtain ⟨_,_,_,last⟩ := followed_ok.mp phase
        obtain ⟨_,_,_,_,bad⟩ := followed_ok.mp last
        cases bad
    | failed bad =>
      cases eq
      rw [turnJoin,followed_error] at bad
      rcases bad with bad|⟨_,_|v,read,endStep⟩
      · exact ⟨[],_,acc,.stepFailure bad,by simp [units],rfl⟩
      · cases endStep.2
      rcases followed_error.mp endStep with ⟨_,_,_,bad⟩|⟨_,front,⟨rfl,_,formed,eq⟩,phase⟩
      · cases bad
      cases eq
      rcases followed_error.mp phase with fail|⟨_,_,_,last⟩
      · exact ⟨[],_,front,.fieldFailure read fail,formed,rfl⟩
      rcases followed_error.mp last with ⟨_,_,_,bad⟩|⟨_,_,_,_,bad⟩ <;> cases bad
    | advance step _ ih =>
      cases eq
      rw [turnJoin,followed_ok] at step
      rcases step with ⟨_,_|v,read,endStep⟩
      · cases endStep.2
      obtain ⟨_,front,⟨rfl,_,formed,eq⟩,phase⟩ := followed_ok.mp endStep
      cases eq
      obtain ⟨_,x,convert,last⟩ := followed_ok.mp phase
      obtain ⟨_,next,⟨rfl,_,written,eq⟩,rfl,eq'⟩ := followed_ok.mp last
      cases eq
      cases eq'
      obtain ⟨xs,why,s,trace,correct,last⟩ := ih rfl
      exact ⟨x::xs,why,s,.more read convert trace,by
        simp only [correct,written,formed,units,List.append_assoc],last⟩
  · rintro ⟨_,_,s,tr,eq,rfl⟩
    induction tr generalizing acc first with
    | done stop =>
      have same : s = acc := Subtype.ext (by simpa only [units,List.append_nil] using eq)
      subst s
      exact Drain.done (.inl ⟨_,none,stop,rfl,rfl⟩)
    | stepFailure fail => exact Drain.failed (.inr ⟨_,fail,rfl⟩)
    | fieldFailure read bad =>
      exact Drain.failed (.inl ⟨_,_,read,.inl ⟨_,s,⟨rfl,s,eq,rfl⟩,.inr ⟨_,bad,rfl⟩⟩⟩)
    | more read convert _ ih =>
      rw [units,←List.append_assoc,←List.append_assoc] at eq
      let next : JSString := ⟨_,Ecma262.Runtime.ArrayJoin.splitBound eq⟩
      let front : JSString := ⟨_,Ecma262.Runtime.ArrayJoin.splitBound (text := next) rfl⟩
      refine Drain.advance ?_ (ih (acc := next) (first := false) eq)
      exact .inl ⟨_,_,read,.inl ⟨_,front,⟨rfl,front,rfl,rfl⟩,
        .inl ⟨_,_,convert,.inl ⟨_,next,⟨rfl,next,rfl,rfl⟩,rfl,rfl⟩⟩⟩⟩

theorem rendered (sep : JSString) (xs : List JSString) :
    units sep true xs .done = List.intercalate sep.val (xs.map Subtype.val) := by
  have same (i : Nat) : units sep (i == 0) xs .done = ArrayJoin.requiredUnits sep i xs none := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      rw [units,ArrayJoin.requiredUnits,←ih]
      cases i <;> rfl
  exact (same 0).trans (ArrayJoin.rendered _ _)

theorem join_result {obj : ObjectId} {arg result : Value} :
    join δ r (.object obj) arg h f (.ok result) ↔
    ∃ a d b next fields, ∃ s : JSString, separator δ r obj arg h a (.ok d) ∧
      method δ obj (.get (key "next") (.object obj)) a b (.ok next) ∧
      Trace δ r ⟨obj,next,false⟩ b f fields .done ∧
      s.val = List.intercalate d.val (fields.map Subtype.val) ∧ result = .string s := by
  simp only [join,ForOfAudit.fromObject,ArgumentAudit.followed_assoc,followed_success]
  simp only [followed_ok,render]
  constructor
  · rintro ⟨_,_,conv,_,_,get,xs,why,s,tr,eq,ans⟩
    cases why <;> cases ans
    exact ⟨_,_,_,_,_,s,conv,get,tr,eq.trans (rendered _ _),rfl⟩
  · rintro ⟨_,_,_,_,_,s,conv,get,tr,eq,rfl⟩
    exact ⟨_,_,conv,_,_,get,_,_,s,tr,eq.trans (rendered _ _).symm,rfl⟩

theorem join_error {obj : ObjectId} {arg : Value} {err : Abrupt} :
    join δ r (.object obj) arg h f (.error err) ↔
    separator δ r obj arg h f (.error err) ∨
    ∃ a d, separator δ r obj arg h a (.ok d) ∧
      (method δ obj (.get (key "next") (.object obj)) a f (.error err) ∨
       ∃ b next, method δ obj (.get (key "next") (.object obj)) a b (.ok next) ∧
         ∃ fields why, Trace δ r ⟨obj,next,false⟩ b f fields why ∧
           (units d true fields why).length < 2^53 ∧
           (why = .stepFailure err ∨ why = .fieldFailure err)) := by
  simp only [join,ForOfAudit.fromObject,ArgumentAudit.followed_assoc,followed_success]
  simp only [followed_error,render]
  refine or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl ?_)))
  refine exists_congr fun _ => exists_congr fun why => ?_
  constructor
  · rintro ⟨s,tr,eq,ans⟩
    refine ⟨tr,?_,?_⟩
    · simp only [JSString.empty,List.nil_append] at eq
      rw [←eq]; exact s.property
    · cases why <;> cases ans
      · exact .inl rfl
      · exact .inr rfl
  · rintro ⟨tr,small,rfl|rfl⟩ <;> exact ⟨⟨_,small⟩,tr,rfl,rfl⟩

end Ecma262.Runtime.IteratorConsumeAudit

module

public import Ecma262.Runtime.IteratorConsumeAudit.Skip
public import Ecma262.Runtime.IteratorVisitAudit.Close
public import Ecma262.Runtime.ObjectGrouping.Base
public import Ecma262.Runtime.ForOfAudit.Head

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords IteratorVisitAudit
open ArgumentAudit (run_take stepValue)
open ForOfAudit (fromObject run_direct)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def hit (bound : Option Nat) (i : Nat) (search value : Value) : Bool :=
  !waiting bound i && value.sameValueZero search

/-- The search counts *all* yielded elements, including those skipped.
After the first eligible SameValueZero match, IteratorClose determines
the outcome. Neither abrupt IteratorStepValue nor exhaustion calls return. -/
inductive Scan (δ : Dispatch) (r : Realm) (it : IteratorRecord) (search : Value)
    (bound : Option Nat) : Nat → Effect Value
  | done (last : stepValue δ r it h f (.ok none)) : Scan δ r it search bound i h f (.ok (.boolean false))
  | fail (last : stepValue δ r it h f (.error err)) : Scan δ r it search bound i h f (.error err)
  | found (get : stepValue δ r it h mid (.ok (some v))) (yes : hit bound i search v = true)
      (result : close δ it (.ok (.boolean true)) mid f out) : Scan δ r it search bound i h f out
  | more (get : stepValue δ r it h mid (.ok (some v))) (no : hit bound i search v = false)
      (rest : Scan δ r it search bound (i+1) mid f out) : Scan δ r it search bound i h f out

private def body (r : Realm) (it : IteratorRecord) (search : Value) (limit x : Number) :
    Program (Number ⊕ Value) := do
  let some v ← it.takeValue r | return .inr (.boolean false)
  if x.lessThan limit == some true then return .inl (x.add .one)
  if v.sameValueZero search then return .inr (← it.close r (.ok (.boolean true)))
  return .inl x

def turn (δ : Dispatch) (r : Realm) (it : IteratorRecord) (search : Value)
    (bound : Option Nat) (i : Nat) : Effect (Number ⊕ Value) :=
  followed (stepValue δ r it) fun
  | none => success (.inr (.boolean false))
  | some v => if hit bound i search v then
      followed (close δ it (.ok (Value.boolean true))) fun x => success (.inr x)
    else success (.inl (count bound (i+1)))

variable {δ : Dispatch} {r : Realm} {h f : Heap} {it : IteratorRecord}
    {search skipped recv : Value} {bound : Option Nat} {limit : Number} {i : Nat} {out : Outcome Value}

private theorem run_turn (valid : Limit limit bound) (i : Nat) :
    run δ (body r it search limit (count bound i)) = turn δ r it search bound i := by
  obtain ⟨comparison,next⟩ := threshold valid i
  simp only [body,turn,Bind.bind,pure,run_bind,run_take]
  apply congrArg (followed _)
  funext result
  cases result with
  | none => exact run_done _
  | some x =>
    cases waiting : waiting bound i <;> simp only [comparison,hit,waiting,Bool.false_eq_true,
      ite_true,ite_false,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and] at next ⊢
    · cases same : x.sameValueZero search <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,run_bind,run_close,run_done,next]
    · simp only [run_done,next]

private theorem transfer (valid : Limit limit bound) :
    Repeats δ h (count bound i) (body r it search limit) f out ↔
      Scan δ r it search bound i h f out := by
  constructor
  · intro p
    have all := EnvironmentRecords.iterate
      (fun h n f out => ∀ j, n = count bound j → Scan δ r it search bound j h f out)
      (by
        intro x y n answer act j eq
        subst n
        rw [←run,run_turn valid,turn,followed_ok] at act
        obtain ⟨_,_|v,step,last⟩ := act
        · obtain ⟨rfl,done⟩ := last
          cases done
          exact .done step
        dsimp only at last
        split at last
        next yes =>
          obtain ⟨_,_,finish,rfl,eq⟩ := followed_ok.mp last
          cases eq; exact .found step yes finish
        next => cases last.2)
      (by
        intro x y n err act j eq
        subst n
        rw [←run,run_turn valid,turn,followed_error] at act
        rcases act with fail|⟨_,_|v,step,last⟩
        · exact .fail fail
        · cases last.2
        dsimp only at last
        split at last
        next yes =>
          rcases followed_error.mp last with fail|⟨_,_,_,_,bad⟩
          · exact .found step yes fail
          · cases bad
        next => cases last.2)
      (by
        intro x y z n next out act ih j eq
        subst n
        rw [←run,run_turn valid,turn,followed_ok] at act
        obtain ⟨_,_|v,step,last⟩ := act
        · cases last.2
        dsimp only at last
        split at last
        next =>
          obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp last
          cases eq
        next no =>
          obtain ⟨rfl,eq⟩ := last
          cases eq
          exact .more step (Bool.eq_false_iff.mpr no) (ih _ rfl)) p
    exact all i rfl
  · intro scan
    induction scan with
    | done last =>
      apply Repeats.stop
      rw [←run,run_turn valid,turn]
      exact .inl ⟨_,none,last,rfl,rfl⟩
    | fail last =>
      apply Repeats.abrupt
      rw [←run,run_turn valid,turn]
      exact .inr ⟨_,last,rfl⟩
    | @found _ _ v _ _ out step yes finish =>
      cases out with
      | ok x =>
        apply Repeats.stop
        rw [←run,run_turn valid,turn]
        refine .inl ⟨_,some v,step,?_⟩
        simp only [yes,ite_true]
        exact .inl ⟨_,x,finish,rfl,rfl⟩
      | error e =>
        apply Repeats.abrupt
        rw [←run,run_turn valid,turn]
        refine .inl ⟨_,some v,step,?_⟩
        simp only [yes,ite_true]
        exact .inr ⟨_,finish,rfl⟩
    | @more _ _ v _ _ _ step no rest ih =>
      refine .more ?_ ih
      rw [←run,run_turn valid,turn]
      refine .inl ⟨_,some v,step,?_⟩
      simp only [no,Bool.false_eq_true,ite_false]
      exact ⟨rfl,rfl⟩

theorem scan (valid : Limit limit bound) :
    run δ (Program.repeatFrom Number.zero (body r it search limit)) =
      Scan δ r it search bound 0 := by
  funext h f out
  apply propext
  rw [run,Conventions.repeat_iff,←start_count bound]
  exact transfer valid

/-- The error object exists before GetMethod("return"). Neither
a throwing getter nor a malformed cleanup result can replace it. -/
def reject (δ : Dispatch) (r : Realm) (o : ObjectId) (fault : Fault) : Effect Value :=
  fun h f out => ∃ e, h.objects e = none ∧ out = .error (.thrown (.object e)) ∧
    ∃ reply, DestructuringAudit.cleanup δ (IteratorFn.initial o)
      (h.set e (errorCell (r.errorProto (.native fault)))) f reply

def includes (δ : Dispatch) (r : Realm) (recv search skipped : Value) : Effect Value :=
  match recv with
  | .object o =>
    match IteratorFn.skipCount skipped with
    | .error fault => reject δ r o fault
    | .ok limit => followed (fromObject δ o) fun it => Scan δ r it search (boundOf limit) 0
  | _ => ReferenceRecords.failure .typeError

private theorem reject_then {o : ObjectId} {fault : Fault} {k : Number → Program Value} :
    run δ (Program.bind (closeWithError r (IteratorFn.initial o) fault) k) = reject δ r o fault := by
  funext h f out
  apply propext
  simp only [run,Conventions.question_iff,SumProof.close_error_iff,reject]
  constructor
  · rintro (⟨_,_,⟨_,_,bad,_⟩,_⟩|⟨_,⟨e,free,eq,reply,act⟩,rfl⟩)
    · cases bad
    exact ⟨e,free,congrArg Except.error (Except.error.inj eq),reply,by rw [←run_cleanup (r := r)];exact act⟩
  · rintro ⟨e,free,rfl,reply,act⟩
    rw [←run_cleanup (r := r)] at act
    exact .inr ⟨_,⟨e,free,rfl,reply,act⟩,rfl⟩

theorem run_includes :
    run δ (IteratorFn.includes r recv search skipped) = includes δ r recv search skipped := by
  cases recv <;> first | exact run_raise _ | skip
  rename_i o
  change run δ (Program.bind ((IteratorFn.initial o).onAbrupt r
      (Program.fromResult (IteratorFn.skipCount skipped))) (fun lim =>
    Program.bind (getIteratorDirect o) (fun it =>
    Program.repeatFrom Number.zero (body r it search lim)))) = _
  rw [includes]
  cases ok : IteratorFn.skipCount skipped with
  | error fault => exact reject_then
  | ok lim =>
    change run δ (Program.bind (getIteratorDirect o)
      (fun it => Program.repeatFrom Number.zero (body r it search lim))) = _
    simp only [run_bind,run_direct,scan (validated ok)]

end Ecma262.Runtime.IteratorConsumeAudit

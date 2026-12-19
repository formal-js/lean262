module

public import Ecma262.Runtime.CollectionAbruptSet

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder CollectionKeys.Combine

variable {p : Context} {h m f : Heap} {s t : State} {e : Abrupt}
    {data : SetData} {it : IteratorRecord} {expect : Bool}

theorem not_lost (seen : Seen p h data) (lost : Lost p h f e) : False := by
  obtain ⟨_,c,live,slot⟩ := read_entries seen
  obtain ⟨_,_,d,here,empty⟩ := lost_iff.mp lost
  rw [live] at here
  cases here
  rw [slot] at empty
  contradiction

theorem interrupted_cases :
    Interrupted p h s f e ↔ Halt p h s f e ∨
      ∃ m t, Move p h s m t ∧ Interrupted p m t f e := by
  constructor
  · rintro ⟨_,_,history,stop⟩
    cases history with
    | nil => exact .inl stop
    | more move tail => exact .inr ⟨_,_,move,_,_,tail,stop⟩
  · rintro (stop|⟨_,_,move,_,_,tail,stop⟩)
    · exact ⟨_,_,.nil,stop⟩
    · exact ⟨_,_,.more move tail,stop⟩

theorem flag_error {b : Bool} :
    Interrupted p h (.inl (.flag b)) f e ↔ Lost p h f e := by
  rw [interrupted_cases]
  simp [Halt,Move,requested,advance,Continue,Failed]

theorem close_false_error (seen : Seen p h data) :
    Interrupted p h (.inl (.closeFalse it)) f e ↔
      CloseError p.δ p.r it h f e ∨ ∃ m, CloseOk p.δ p.r it h m ∧ Lost p m f e := by
  rw [interrupted_cases]
  constructor
  · rintro ((lost|⟨_,_,stop⟩)|⟨_,_,⟨_,_,ok,rfl⟩,tail⟩)
    · exact False.elim (not_lost seen lost)
    · exact .inl stop
    · exact .inr ⟨_,ok,flag_error.mp tail⟩
  · rintro (fail|⟨_,ok,lost⟩)
    · exact .inl (.inr ⟨_,seen,fail⟩)
    · exact .inr ⟨_,_,⟨_,seen,ok,rfl⟩,flag_error.mpr lost⟩

def predicateKeys (expect : Bool) : Keys := if expect then .superset else .disjoint
def checking (it : IteratorRecord) (expect : Bool) : State :=
  .inl (.iterate it (predicateKeys expect) [])

private theorem next_state (current : SetData) (value : Option Value) :
    Sum.inl (β := Action IteratorRecord) (afterKey it (predicateKeys expect) [] current value) =
    match value with
    | none => .inl (.flag true)
    | some k => if setHas current k = expect then checking it expect else .inl (.closeFalse it) := by
  cases value with
  | none => cases expect <;> rfl
  | some k =>
    cases expect <;> cases test : setHas current k <;> simp [predicateKeys,afterKey,test,checking]

/-- The first iterator failure propagates immediately. An early exit
performs IteratorClose exactly at the first mismatched membership result.
Lost accounts explicitly for dispatches which destroy the receiver slot. -/
def StopKeys (p : Context) (it : IteratorRecord) (expect : Bool) (h f : Heap) (e : Abrupt) :=
  Runs p.δ h (SumProof.readNext p.r it) f (.error e) ∨
  ∃ after value, Runs p.δ h (SumProof.readNext p.r it) after (.ok value) ∧
    (Lost p after f e ∨
     ∃ k current, value = some k ∧ Seen p after current ∧ setHas current k = !expect ∧
       (CloseError p.δ p.r it after f e ∨
        ∃ m, CloseOk p.δ p.r it after m ∧ Lost p m f e))

private theorem past_prefix (seen : Seen p h data)
    (history : Prefix (Move p) h s m t) (stop : Halt p m t f e)
    (state : s = checking it expect) :
    ∃ events last, KeysPrefix p it expect h events last ∧ StopKeys p it expect last f e := by
  induction history generalizing data with
  | nil =>
    subst_vars
    rcases stop with lost|⟨_,_,fail|⟨after,value,step,lost⟩⟩
    · exact False.elim (not_lost seen lost)
    · exact ⟨[],_,.nil,.inl fail⟩
    · exact ⟨[],_,.nil,.inr ⟨_,_,step,.inl lost⟩⟩
  | more move tail ih =>
    subst_vars
    obtain ⟨_,_,value,current,step,read,eq⟩ := move
    rw [next_state] at eq
    have rest : Interrupted _ _ _ _ _ := ⟨_,_,tail,stop⟩
    cases value with
    | none =>
      subst_vars
      exact False.elim (not_lost read (flag_error.mp rest))
    | some k =>
      dsimp only at eq
      by_cases pass : setHas current k = expect
      · rw [ite_eq_left pass] at eq
        obtain ⟨events,last,passed,endStep⟩ := ih read stop eq
        rw [← SumProof.take_value] at step
        exact ⟨_,_,.more step read pass passed,endStep⟩
      · rw [ite_eq_right pass] at eq
        subst_vars
        have fail : setHas current k = !expect := by
          cases v : setHas current k <;> cases expect <;> simp_all
        exact ⟨[],_,.nil,.inr ⟨_,_,step,.inr ⟨k,current,rfl,read,fail,
          (close_false_error read).mp rest⟩⟩⟩

private theorem next_move {k : Value} {current : SetData} (seen : Seen p h data)
    (step : Runs p.δ h (SumProof.readNext p.r it) m (.ok (some k))) (read : Seen p m current) :
    Move p h (checking it expect) m
      (if setHas current k = expect then checking it expect else .inl (.closeFalse it)) := by
  refine ⟨data,seen,_,_,step,read,?_⟩
  exact (next_state current (some k)).symm

private theorem via_prefix {events : Events} (seen : Seen p h data)
    (hist : KeysPrefix p it expect h events m) (stop : StopKeys p it expect m f e) :
    Interrupted p h (checking it expect) f e := by
  induction hist generalizing data with
  | nil =>
    rw [interrupted_cases]
    rcases stop with fail|⟨after,value,step,lost|⟨k,current,rfl,read,fail,reason⟩⟩
    · exact .inl (.inr ⟨_,seen,.inl fail⟩)
    · exact .inl (.inr ⟨_,seen,.inr ⟨_,_,step,lost⟩⟩)
    · have move := next_move (expect := expect) seen step read
      simp only [fail,Bool.not_eq_self,ite_false] at move
      exact .inr ⟨_,_,move,(close_false_error read).mpr reason⟩
  | more step read pass _ ih =>
    rw [SumProof.take_value] at step
    have move := next_move (expect := expect) seen step read
    rw [ite_eq_left pass] at move
    exact interrupted_cases.mpr (.inr ⟨_,_,move,ih read stop⟩)

theorem keys_error (seen : Seen p h data) :
    Interrupted p h (checking it expect) f e ↔
      ∃ events last, KeysPrefix p it expect h events last ∧ StopKeys p it expect last f e := by
  constructor
  · rintro ⟨_,_,history,stop⟩
    exact past_prefix seen history stop rfl
  · rintro ⟨_,_,history,stop⟩
    exact via_prefix seen history stop

/-- No return lookup if acquiring the keys iterator failed, or if the
call, result object check, done getter, or value getter of readNext failed. -/
def KeysFailure (p : Context) (expect : Bool) (h f : Heap) (e : Abrupt) :=
  Runs p.δ h (RequestKeys p) f (.error e) ∨
    ∃ m it, Runs p.δ h (RequestKeys p) m (.ok it) ∧
      (Lost p m f e ∨ ∃ data events last, Seen p m data ∧
        KeysPrefix p it expect m events last ∧ StopKeys p it expect last f e)

def startKeys (expect : Bool) : State :=
  .inr (.getIterator (fun it _ => .iterate it (predicateKeys expect) []))

theorem start_keys_error (seen : Seen p h data) :
    Interrupted p h (startKeys expect) f e ↔ KeysFailure p expect h f e := by
  rw [interrupted_cases]
  constructor
  · rintro ((lost|⟨_,_,fail|⟨_,_,got,lost⟩⟩)|⟨_,_,⟨_,_,it,copy,⟨got,read⟩,rfl⟩,tail⟩)
    · exact False.elim (not_lost seen lost)
    · exact .inl fail
    · exact .inr ⟨_,_,got,.inl lost⟩
    · obtain ⟨_,_,hist,stop⟩ := (keys_error (expect := expect) (it := it) read).mp tail
      exact .inr ⟨_,_,got,.inr ⟨_,_,_,read,hist,stop⟩⟩
  · rintro (fail|⟨_,_,got,lost|⟨_,_,_,read,hist,stop⟩⟩)
    · exact .inl (.inr ⟨_,seen,.inl fail⟩)
    · exact .inl (.inr ⟨_,seen,.inr ⟨_,_,got,lost⟩⟩)
    · exact .inr ⟨_,_,⟨_,seen,_,_,⟨got,read⟩,rfl⟩,(keys_error read).mpr ⟨_,_,hist,stop⟩⟩

end Ecma262.Runtime.CollectionAbrupt

module

public import Ecma262.Runtime.ArrayFrom.Iterator

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArgumentAudit (stepValue)
open ArrayCallbacks (name)
variable {a : Source} {e : Abrupt}

theorem overflow (full : i ≥ 2^53-1) :
    turn δ a i h final out ↔ ∃ id reply,
      h.objects id = none ∧
      Runs δ (h.set id (errorCell (a.realm.errorProto (.native .typeError))))
        (ZipAudit.closing a.realm a.it) final reply ∧
      out = .error (.thrown (.object id)) := by
  rw [turn,ite_eq_left full]
  simp only [followed,allocate,close_throw]
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,⟨_,work⟩,rfl⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq
      exact ⟨_,_,free,work,rfl⟩
    · contradiction
  · rintro ⟨id,reply,free,work,rfl⟩
    exact .inl ⟨_,id,⟨_,free,rfl,rfl⟩,⟨_,work⟩,rfl⟩

/-- The unique way to go on is one new iterator item, one optional
mapping and a successful definition. -/
theorem next_iff : turn δ a i h final (.ok (.inl next)) ↔
    i < 2^53-1 ∧ next = i+1 ∧
    ∃ k m v z result, Index.Spelling k i ∧
      stepValue δ a.realm a.it h m (.ok (some v)) ∧
      mapped δ a.mapper a.thisArg v i m z (.ok result) ∧
      define δ a.array k result z final (.ok ()) := by
  by_cases full : i ≥ 2^53-1
  · simp [overflow full,show ¬ i < 2^53-1 by omega]
  rw [turn,ite_eq_right full]
  simp only [followed_ok,name]
  constructor
  · rintro ⟨_,k,⟨rfl,_,eq,spell⟩,_,_|v,take,work⟩
    · simp [followed_ok,success] at work
    · cases eq
      obtain ⟨_,_,act,rfl,result⟩ := followed_ok.mp work
      cases result
      obtain ⟨_,_,map,put⟩ := followed_ok.mp (guarded_ok.mp act)
      exact ⟨by omega,rfl,_,_,_,_,_,spell,take,map,put⟩
  · rintro ⟨_,rfl,k,_,v,_,_,spell,take,map,put⟩
    exact ⟨_,k,⟨rfl,_,rfl,spell⟩,_,some v,take,.inl
      ⟨_,(),guarded_ok.mpr (.inl ⟨_,_,map,put⟩),rfl,rfl⟩⟩

theorem done_iff : turn δ a i h final (.ok (.inr v)) ↔
    i < 2^53-1 ∧ ∃ k m, Index.Spelling k i ∧
      stepValue δ a.realm a.it h m (.ok none) ∧ finish δ a.array i m final (.ok v) := by
  by_cases full : i ≥ 2^53-1
  · simp [overflow full,show ¬ i < 2^53-1 by omega]
  rw [turn,ite_eq_right full]
  simp only [followed_ok,name]
  constructor
  · rintro ⟨_,k,⟨rfl,_,eq,spell⟩,_,_|x,take,work⟩
    · cases eq
      obtain ⟨_,_,act,rfl,result⟩ := followed_ok.mp work
      cases result
      exact ⟨by omega,_,_,spell,take,act⟩
    · simp [followed_ok,success] at work
  · rintro ⟨_,k,_,spell,take,done⟩
    exact ⟨_,k,⟨rfl,_,rfl,spell⟩,_,none,take,.inl ⟨_,_,done,rfl,rfl⟩⟩

theorem failed_iff (room : i < 2^53-1) :
    turn δ a i h final (.error e) ↔ ∃ k, Index.Spelling k i ∧
    (stepValue δ a.realm a.it h final (.error e) ∨
      (∃ m, stepValue δ a.realm a.it h m (.ok none) ∧ finish δ a.array i m final (.error e)) ∨
      ∃ m v, stepValue δ a.realm a.it h m (.ok (some v)) ∧
        guarded δ a.realm a.it (put δ a k v i) m final (.error e)) := by
  rw [turn,ite_eq_right (Nat.not_le_of_lt room)]
  simp only [followed_error,name]
  constructor
  · rintro (⟨_,_,bad,_⟩|⟨_,k,⟨rfl,_,eq,spell⟩,bad⟩)
    · contradiction
    cases eq
    refine ⟨_,spell,?_⟩
    rcases bad with first|⟨_,_|v,take,later⟩
    · exact .inl first
    · exact .inr (.inl ⟨_,take,by simpa [followed_error,success] using later⟩)
    · exact .inr (.inr ⟨_,_,take,by simpa [followed_error,success] using later⟩)
  · rintro ⟨k,spell,bad⟩
    refine .inr ⟨_,k,⟨rfl,_,rfl,spell⟩,?_⟩
    rcases bad with first|⟨_,take,last⟩|⟨_,v,take,last⟩
    · exact .inl first
    · exact .inr ⟨_,none,take,.inr ⟨_,last,rfl⟩⟩
    · exact .inr ⟨_,some v,take,.inr ⟨_,last,rfl⟩⟩

theorem put_error {k : Key} :
    put δ a k v i h final (.error e) ↔
    mapped δ a.mapper a.thisArg v i h final (.error e) ∨
      ∃ m y, mapped δ a.mapper a.thisArg v i h m (.ok y) ∧
        define δ a.array k y m final (.error e) :=
  followed_error

/-- Every completing execution consumes a finite sequence of successful
steps before a unique terminal kind. The counter is the number of writes,
including on the overflow branch. -/
inductive Writes (δ : Dispatch) (a : Source) :
    Heap → Nat → Nat → Heap → Prop
  | nil {h : Heap} {i : Nat} : Writes δ a h i 0 h
  | cons {h mid final : Heap} {i n : Nat}
      (step : turn δ a i h mid (.ok (.inl (i+1))))
      (tail : Writes δ a mid (i+1) n final) : Writes δ a h i (n+1) final

theorem Writes.limit (p : Writes δ a h 0 n final) : n ≤ 2^53-1 := by
  suffices ∀ {i}, Writes δ a h i n final → i ≤ 2^53-1 → i+n ≤ 2^53-1 by
    simpa using this p (by decide)
  clear p
  intro i work
  induction work with
  | nil => simp
  | cons step _ ih =>
    have room := (next_iff.mp step).1
    have bound := ih (by omega)
    omega

def terminal : Outcome Value → Outcome Advance
  | .error e => .error e
  | .ok x => .ok (.inr x)

theorem drain_iff : Drain δ a h i final out ↔
    ∃ n m, Writes δ a h i n m ∧ turn δ a (i+n) m final (terminal out) := by
  constructor
  · intro act
    induction act with
    | done last | failed last => exact ⟨0,_,.nil,last⟩
    | advance step _ ih =>
      obtain ⟨_,eq,_⟩ := next_iff.mp step
      subst_vars
      obtain ⟨n,_,steps,last⟩ := ih
      exact ⟨n+1,_,.cons step steps,by simpa [Nat.add_assoc,Nat.add_comm 1] using last⟩
  · rintro ⟨n,m,steps,last⟩
    induction steps with
    | nil => cases out <;> first | exact .done last | exact .failed last
    | cons step _ ih =>
      exact .advance step (ih (by simpa [Nat.add_assoc,Nat.add_comm 1] using last))

end Ecma262.Runtime.ArrayFrom

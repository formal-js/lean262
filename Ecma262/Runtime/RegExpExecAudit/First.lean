module

public import Ecma262.Runtime.RegExpExecAudit.Public

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RegExp (MatchResult)

inductive Choice where
  | blocked
  | miss
  | hit (i : Nat) (result : MatchResult)

abbrev next (s : JSString) (slots : RegExp.Slots) (i : Nat) :=
  RegExp.advanceStringIndex s i (RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags))

/-- No choice of fuel. An absent matcher answer is distinct from a
matching failure. Only the latter can advance the search position. -/
noncomputable def first (s : JSString) (slots : RegExp.Slots) (i : Nat) : Choice :=
  if _h : s.val.length < i then .miss
  else match RegExp.matchAt slots s i with
    | none => .blocked
    | some (some m) => .hit i m
    | some none =>
      if slots.flags.val.contains 121 then .miss else first s slots (next s slots i)
termination_by s.val.length + 1 - i
decreasing_by
  have more : i < next s slots i :=
    (advance_bound (s := s) (Nat.lt_of_le_of_lt (Nat.le_of_not_gt _h) s.property)).1
  omega

def save (δ : Dispatch) (obj : ObjectId) (slots : RegExp.Slots) (index : Nat) : Effect Unit :=
  if needsIndex slots then writeIndex δ obj (Number.ofInt index) else success ()

/-- All potentially observable changes occur after selecting the first
answer. On a match the strict lastIndex write precedes array creation,
and the array reports the start index of the hit. -/
def settle (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) (slots : RegExp.Slots) :
    Choice → Effect (Option ObjectId)
  | .blocked => unavailable
  | .miss => followed (save δ obj slots 0) fun _ => success none
  | .hit i m => followed (save δ obj slots m.stop) fun _ =>
      followed (run δ (regExpResultArray r s (slots.start s i) m slots.pattern
        (slots.flags.val.contains 100)))
        fun array => success (some array)

private def emit (a : Effect α) : Effect (Nat ⊕ α) :=
  followed a fun x => success (.inr x)

private theorem once {step : Nat → Effect (Nat ⊕ α)} {a : Effect α} {o : Outcome α}
    (terminal : step i = emit a) : Loop step i h f o ↔ a h f o := by
  constructor
  · intro go
    cases go with
    | stop last =>
      rw [terminal,emit,followed_ok] at last
      obtain ⟨_,_,done,rfl,eq⟩ := last
      cases eq
      exact done
    | fail last => simpa [terminal,emit,followed_error,success] using last
    | next first _ => simp [terminal,emit,followed_ok,success] at first
  · intro go
    cases o with
    | ok x => apply Loop.stop; rw [terminal]; exact .inl ⟨_,_,go,rfl,rfl⟩
    | error e => apply Loop.fail; rw [terminal]; exact .inr ⟨_,go,rfl⟩

private theorem more {step : Nat → Effect (Nat ⊕ α)} {o : Outcome α}
    (again : step i = success (.inl j)) : Loop step i h f o ↔ Loop step j h f o := by
  constructor
  · intro go
    cases go with
    | stop last | fail last => simp [again,success] at last
    | next first rest =>
      rw [again] at first
      obtain ⟨rfl,eq⟩ := first
      cases eq
      exact rest
  · exact fun go => .next (by rw [again]; exact ⟨rfl,rfl⟩) go

private theorem attempt_only {m : Option MatchResult}
    (eq : RegExp.matchAt slots s i = some m) : attempt slots s i = success m := by
  funext h f out
  simp [attempt,eq,success]

private theorem attempt_blocked (eq : RegExp.matchAt slots s i = none)
    (k : Option MatchResult → Effect (Nat ⊕ Option ObjectId)) :
    followed (attempt slots s i) k = emit unavailable := by
  funext h f out
  simp [attempt,eq,emit,followed,unavailable]

theorem loop_iff {i : Nat} {o : Outcome (Option ObjectId)} :
    Loop (search δ r obj s slots) i h f o ↔ settle δ r obj s slots (first s slots i) h f o := by
  rw [first]
  by_cases past : s.val.length < i
  · rw [dite_eq_left past]
    apply once
    simp only [search,ite_eq_left past,emit,settle,save,followed_assoc,followed_success]
    rfl
  · rw [dite_eq_right past]
    cases eq : RegExp.matchAt slots s i with
    | none =>
      apply once
      rw [search,ite_eq_right past]
      exact attempt_blocked eq _
    | some result =>
      cases result with
      | some m =>
        apply once
        simp only [search,ite_eq_right past,attempt_only eq,followed_success,emit,settle,
          save,followed_assoc]
      | none =>
        cases sticky : slots.flags.val.contains 121 with
        | true =>
          apply once
          simp only [search,ite_eq_right past,attempt_only eq,followed_success,sticky,
            ite_true,emit,settle,save,needsIndex,Bool.or_true,followed_assoc]
          rfl
        | false =>
          have retry : search δ r obj s slots i = success (.inl (next s slots i)) := by
            simp only [search,ite_eq_right past,attempt_only eq,followed_success,sticky,
              Bool.false_eq_true,ite_false]
          rw [more retry]
          exact loop_iff (i := next s slots i)
termination_by s.val.length + 1 - i
decreasing_by
  have later : i < next s slots i :=
    (advance_bound (s := s) (Nat.lt_of_le_of_lt (Nat.le_of_not_gt past) s.property)).1
  omega

/-- The index used here is the one read by ToLength. The pattern and
flags come from *its final heap*. A re-entrant conversion may have
recompiled the receiver in the meantime. -/
theorem intrinsic_iff {o : Outcome (Option ObjectId)} :
    intrinsic δ r obj s h f o ↔
      (∃ mid i cell slots, readLength δ r obj (key "lastIndex") h mid (.ok i) ∧
        mid.objects obj = some cell ∧ cell.regExp = some slots ∧
        settle δ r obj s slots (first s slots (if needsIndex slots then i else 0)) mid f o) ∨
      (∃ e, readLength δ r obj (key "lastIndex") h f (.error e) ∧ o = .error e) := by
  unfold intrinsic followed
  apply or_congr_left
  constructor
  · rintro ⟨_,_,len,⟨_,_,⟨_,found,rfl,eq⟩,_,slot,loop⟩|⟨_,⟨_,_,_,bad⟩,_⟩⟩
    · cases eq; exact ⟨_,_,_,_,len,found,slot,loop_iff.mp loop⟩
    · contradiction
  · rintro ⟨_,_,_,_,len,found,slot,answer⟩
    exact ⟨_,_,len,.inl ⟨_,_,⟨_,found,rfl,rfl⟩,_,slot,loop_iff.mpr answer⟩⟩

/-- The strict lastIndex write can itself abort. Result creation is
attempted only on successful writes, in the heap produced by the write. -/
theorem hit_error {m : MatchResult} :
    settle δ r obj s slots (.hit i m) h f (.error err) ↔
      save δ obj slots m.stop h f (.error err) ∨
      ∃ mid, save δ obj slots m.stop h mid (.ok ()) ∧
        Runs δ mid (regExpResultArray r s (slots.start s i) m slots.pattern
          (slots.flags.val.contains 100)) f (.error err) := by
  simp only [settle,followed_error,success,run,reduceCtorEq,and_false,exists_false,or_false]
  exact or_congr_right ⟨fun ⟨_,_,go⟩ => ⟨_,go⟩,fun ⟨_,go⟩ => ⟨_,(),go⟩⟩

/-- For non-Unicode patterns each earlier attempt from the initial
position up to the match fails. A sticky hit can only occur at the initial position. -/
theorem first_hit {i j : Nat} {m : MatchResult} (hit : first s slots i = .hit j m) :
    i ≤ j ∧ j ≤ s.val.length ∧ RegExp.matchAt slots s j = some (some m) ∧
    (slots.flags.val.contains 121 = true → i = j) ∧
    (RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags) = false →
      ∀ k, i ≤ k → k < j → RegExp.matchAt slots s k = some none) := by
  rw [first] at hit
  split at hit
  · contradiction
  rename_i bound
  split at hit
  · contradiction
  · rename_i ans eq
    cases hit
    exact ⟨Nat.le_refl _,Nat.le_of_not_gt bound,eq,fun _ => rfl,by intros;omega⟩
  · rename_i eq
    split at hit
    · contradiction
    rename_i movable
    have advanced : i < next s slots i :=
      (advance_bound (s := s) (Nat.lt_of_le_of_lt (Nat.le_of_not_gt bound) s.property)).1
    obtain ⟨later,last,matchAt,_,every⟩ := first_hit hit
    refine ⟨Nat.le_trans (Nat.le_of_lt advanced) later,last,matchAt,
      fun sticky => False.elim (movable sticky),?_⟩
    intro flag k ge lt
    by_cases same : k = i
    · subst k; exact eq
    apply every flag _ _ lt
    rw [next,advance,flag]
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    omega
termination_by s.val.length + 1 - i
decreasing_by omega

end Ecma262.Runtime.RegExpExecAudit

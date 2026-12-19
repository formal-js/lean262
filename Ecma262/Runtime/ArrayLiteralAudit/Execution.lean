module

public import Ecma262.Runtime.DestructuringAudit.Fresh.Definition
public import Ecma262.Runtime.LiteralObjects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open ReferenceRecords ArgumentAudit LiteralObjects
open DestructuringAudit (appendValue run_define)

variable {δ : Dispatch} {r : Realm} {o : ObjectId}

/-- One Set with Throw = true after the entire run of elided positions.
The counter stays a mathematical integer, including after 𝔽 rounds it. -/
def lengthWrite (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Nat :=
  followed (method δ o (.set lengthKey (.number (Number.ofInt n)) (.object o))) fun ok =>
    if ok then success n else ReferenceRecords.failure .typeError

def store (δ : Dispatch) (o : ObjectId) (i : Nat) (v : Value) : Effect Nat :=
  followed (appendValue δ o i v) fun _ => success (i+1)

theorem run_holes (i width : Nat) :
    run δ (accumulateElision o i width) = lengthWrite δ o (i+width) := by
  simp only [accumulateElision,set,Bind.bind,pure,run_bind,run_done,run_invoke,followed_assoc,
    lengthWrite]
  congr 1
  funext ok
  cases ok <;> simp only [Bool.not_false,Bool.not_true,Bool.and_true, Bool.false_eq_true,ite_true,ite_false,run_raise,run_done]
  · exact (followed_failure _ _)
  · exact (followed_success _ _)

theorem run_single (i : Nat) (v : Value) : run δ (addElement o i v) = store δ o i v := by
  simp only [addElement,store,appendValue,Bind.bind,pure,run_bind,run_done,run_define,followed_assoc]

/-- No IteratorClose follows an abrupt IteratorStepValue. A definition
is made before the following step. The assertion-failure case is explicit
for arbitrary dispatches and excluded for a ready array in Boundaries. -/
inductive Spread (δ : Dispatch) (r : Realm) (o : ObjectId) (it : IteratorRecord) :
    Nat → Effect Nat where
  | done (last : stepValue δ r it h final (.ok none)) :
      Spread δ r o it index h final (.ok index)
  | abrupt (failed : stepValue δ r it h final (.error err)) :
      Spread δ r o it index h final (.error err)
  | failedDefinition (next : stepValue δ r it h mid (.ok (some v)))
      (failed : appendValue δ o index v mid final (.error err)) :
      Spread δ r o it index h final (.error err)
  | more (next : stepValue δ r it h mid (.ok (some v)))
      (wrote : appendValue δ o index v mid stored (.ok ()))
      (rest : Spread δ r o it (index+1) stored final out) :
      Spread δ r o it index h final out

variable {h final : Heap} {it : IteratorRecord}

private def step (r : Realm) (o : ObjectId) (it : IteratorRecord) (i : Nat) : Program (Nat ⊕ Nat) := do
  let some v ← it.takeValue r | return .inr i
  return .inl (← addElement o i v)

private theorem run_step (i : Nat) :
    run δ (step r o it i) = followed (stepValue δ r it) fun
      | none => success (.inr i)
      | some v => followed (appendValue δ o i v) fun _ => success (.inl (i+1)) := by
  simp only [step,Bind.bind,pure,run_bind,run_take]
  congr 1
  funext opt
  cases opt with
  | none => exact run_done _
  | some => simp only [run_bind,run_single,store,run_done,followed_assoc,followed_success]

private theorem repeat_iff :
    Repeats δ h i (step r o it) final out ↔ Spread δ r o it i h final out := by
  constructor
  · intro seq
    refine EnvironmentRecords.iterate (fun initial index stop result =>
      Spread δ r o it index initial stop result) ?_ ?_ ?_ seq
    · intro before after prior answer action
      change run δ _ _ _ _ at action
      rw [run_step,followed_ok] at action
      obtain ⟨_,_|v,next,rest⟩ := action
      · obtain ⟨rfl,eq⟩ := rest
        cases eq; exact .done next
      · obtain ⟨_,_,_,_,bad⟩ := followed_ok.mp rest
        cases bad
    · intro before after prior err action
      change run δ _ _ _ _ at action
      rw [run_step,followed_error] at action
      rcases action with fail|⟨_,_|v,next,rest⟩
      · exact .abrupt fail
      · cases rest.2
      · rcases followed_error.mp rest with fail|⟨_,_,_,_,bad⟩
        · exact .failedDefinition next fail
        · cases bad
    · intro before mid after prior next result action ih
      change run δ _ _ _ _ at action
      rw [run_step,followed_ok] at action
      obtain ⟨_,_|v,read,rest⟩ := action
      · cases rest.2
      · obtain ⟨_,_,wrote,rfl,eq⟩ := followed_ok.mp rest
        cases eq
        exact .more read wrote ih
  · intro proof
    induction proof with
    | done last =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [run_step,followed_ok]
      exact ⟨_,_,last,rfl,rfl⟩
    | abrupt failed =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [run_step,followed_error]
      exact .inl failed
    | failedDefinition next failed =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [run_step,followed_error]
      exact .inr ⟨_,_,next,followed_error.mpr (.inl failed)⟩
    | more next wrote _ ih =>
      refine Repeats.more ?_ ih
      change run δ _ _ _ _
      rw [run_step,followed_ok]
      exact ⟨_,_,next,followed_ok.mpr ⟨_,_,wrote,rfl,rfl⟩⟩

theorem run_spread (i : Nat) (expr : Evaluation) :
    run δ (accumulateSpread r o i expr) =
      followed (evaluateValue δ r expr) fun source =>
      followed (sync δ r source) fun it => Spread δ r o it i := by
  simp only [accumulateSpread,Bind.bind,run_bind,run_eval,run_sync]
  congr 1
  funext source
  congr 1
  funext current h final out
  apply propext
  change Runs δ h (Program.repeatFrom i (step r o current)) final out ↔ _
  exact Conventions.repeat_iff.trans repeat_iff

def accumulateOne (δ : Dispatch) (r : Realm) (o : ObjectId) (item : LiteralElement)
    (i : Nat) : Effect Nat :=
  match item with
  | .elision n => lengthWrite δ o (i+n)
  | .single expr => followed (evaluateValue δ r expr) (store δ o i)
  | .spread expr => followed (evaluateValue δ r expr) fun source =>
      followed (sync δ r source) fun current => Spread δ r o current i

def accumulate (δ : Dispatch) (r : Realm) (o : ObjectId) : List LiteralElement → Nat → Effect Nat
  | [], i => success i
  | item :: rest, i => followed (accumulateOne δ r o item i) (accumulate δ r o rest)

/-- Splitting at the derived ElementList recovers the recursive order
of the syntax-directed operation, on both normal and abrupt paths. -/
theorem append (xs ys : List LiteralElement) (i : Nat) :
    accumulate δ r o (xs ++ ys) i = followed (accumulate δ r o xs i) (accumulate δ r o ys) := by
  induction xs generalizing i with
  | nil => simp only [List.nil_append,accumulate,followed_success]
  | cons _ _ ih =>
    simp only [List.cons_append,accumulate,followed_assoc]
    congr 1; exact funext ih

theorem run_accumulation (xs : List LiteralElement) (i : Nat) :
    run δ (arrayAccumulation r o i xs) = accumulate δ r o xs i := by
  induction xs generalizing i with
  | nil => exact run_done _
  | cons x xs ih =>
    unfold arrayAccumulation at *
    rw [List.foldlM_cons,accumulate]
    cases x <;> simp only [accumulateOne,Bind.bind,run_bind,run_holes,run_spread,run_eval,
      run_single] <;> congr 1 <;> exact funext ih

theorem prefix_failure (failed : Runs δ h (arrayAccumulation r o i xs) final (.error err))
    (ys : List LiteralElement) :
    Runs δ h (arrayAccumulation r o i (xs ++ ys)) final (.error err) := by
  change run δ _ _ _ _ at failed ⊢
  rw [run_accumulation] at failed
  rw [run_accumulation,append,followed_error]
  exact .inl failed

def evaluate (δ : Dispatch) (r : Realm) (xs : List LiteralElement) : Effect Value :=
  followed (allocate (ArrayInstances.initial r 0)) fun obj =>
  followed (accumulate δ r obj xs 0) fun _ => success (.object obj)

theorem run_literal (xs : List LiteralElement) :
    run δ (arrayLiteral r xs) = evaluate δ r xs := by
  simp only [arrayLiteral,evaluate,Bind.bind,pure,run_bind,run_done,run_accumulation]
  exact congrArg (fun p => followed p _) (run_alloc (ArrayInstances.initial r 0))

end Ecma262.Runtime.ArrayLiteralAudit

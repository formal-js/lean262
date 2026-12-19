module

public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.ArrayMoves.Series
public import Ecma262.Runtime.RegExpReplaceAudit.Captures
public import Ecma262.Runtime.Uint8Audit.Shared

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit
open ArrayMoves (Prefix yielding)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f : Heap} {i n : Nat} {step : Nat → Effect Unit}

/-- A sequence of exactly n accesses unless one of them fails. -/
def actions (step : Nat → Effect Unit) (i : Nat) : Nat → Effect Unit
  | 0 => success ()
  | n+1 => followed (step i) fun _ => actions step (i+1) n

theorem run_actions {body : Nat → PUnit → Program (ForInStep PUnit)}
    (one : ∀ j, i ≤ j → j < i+n → run δ (body j .unit) = yielding (step j)) :
    run δ (Program.bind (forIn (List.range' i n) PUnit.unit body)
      (fun _ => .done ())) = actions step i n := by
  induction n generalizing i with
  | zero => exact run_done _
  | succ n ih =>
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc,actions]
    rw [run_bind,one i (Nat.le_refl _) (by omega),yielding,followed_assoc]
    simp only [followed_success]
    exact congrArg (followed (step i)) (funext fun _ => ih fun j lo hi => one j (by omega) (by omega))

private theorem bridge (o : ObjectId) :
    (followed (actions step i n) fun _ => success (.object o : Value)) =
      ArrayMoves.series step o i n := by
  induction n generalizing i with
  | zero => rw [actions,followed_success,ArrayMoves.series]
  | succ n ih => rw [actions,followed_assoc,ArrayMoves.series]; exact congrArg _ (funext fun _ => ih)

theorem actions_ok :
    actions step i n h f (.ok ()) ↔ Prefix step i n h f := by
  have law := ArrayMoves.series_ok (step := step) (i := i) (n := n) (h := h) (z := f)
    (o := ⟨0⟩) (v := .object ⟨0⟩)
  rw [←bridge,followed_ok] at law
  exact ⟨fun ok => (law.mp ⟨f,(),ok,rfl,rfl⟩).2,fun pre => by
    obtain ⟨_,⟨⟩,ran,rfl,_⟩ := law.mpr ⟨rfl,pre⟩
    exact ran⟩

theorem actions_error {e : Abrupt} :
    actions step i n h f (.error e) ↔
      ∃ j < n, ∃ m, Prefix step i j h m ∧ step (i+j) m f (.error e) := by
  have law := ArrayMoves.series_error (step := step) (i := i) (n := n) (h := h) (z := f)
    (o := ⟨0⟩) (e := e)
  simpa only [←bridge,followed_error,success,reduceCtorEq,and_false,exists_false,or_false] using law

theorem within {p : Effect α} {k k' : α → Effect β}
    (same : ∀ x {a b}, p a b (.ok x) → k x = k' x) : followed p k = followed p k' := ReferenceRecords.followed_congr same

def need : Option α → Effect α
  | none => unavailable
  | some x => success x

theorem run_need (v : Option α) : run δ (required v) = need v := by
  cases v with
  | none => exact run_missing
  | some x =>
    funext h f out
    apply propext
    constructor
    · intro ok
      obtain ⟨_,eq,rfl,rfl⟩ := EnvironmentRecords.issued ok
      cases eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .step .resolve .done

def buffer (o : ObjectId) : Effect BufferSlots :=
  followed (objectSlot o) fun cell => need cell.buffer

theorem run_buffer (o : ObjectId) : run δ (bufferSlots o) = buffer o := by
  simp only [bufferSlots,Bind.bind,run_bind,run_read,run_need,buffer]

theorem buffer_ok {o : ObjectId} {b : BufferSlots} :
    buffer o h f (.ok b) ↔ f = h ∧ ∃ c, h.objects o = some c ∧ c.buffer = some b := by
  rw [buffer,followed_ok]
  constructor
  · rintro ⟨_,c,⟨_,found,rfl,eq⟩,ok⟩
    cases eq
    cases slot : c.buffer with
    | none => rw [slot] at ok; exact ok.elim
    | some v =>
      rw [slot] at ok
      obtain ⟨rfl,eq⟩ := ok
      cases eq
      exact ⟨rfl,_,found,slot⟩
  · rintro ⟨rfl,c,found,slot⟩
    exact ⟨_,_,⟨c,found,rfl,rfl⟩,by rw [slot]; exact ⟨rfl,rfl⟩⟩

def extent (offset : Option Nat) (dst src : Nat) : Effect Nat :=
  match offset with
  | none => ReferenceRecords.failure .rangeError
  | some n => if src + n > dst then ReferenceRecords.failure .rangeError else success n

theorem run_extent (offset : Option Nat) (dst src : Nat) :
    run δ (TypedFn.checkExtent offset dst src) = extent offset dst src := by
  cases offset with
  | none => exact run_raise _
  | some n =>
    by_cases bad : src+n > dst <;>
      simp only [TypedFn.checkExtent,extent,bad,ite_true,ite_false,pure,run_done,run_raise]

theorem extent_iff {offset : Option Nat} {dst src start : Nat} :
    extent offset dst src h f (.ok start) ↔
      offset = some start ∧ src+start ≤ dst ∧ f = h := by
  cases offset with
  | none => simp [extent,ReferenceRecords.failure]
  | some i =>
    simp only [extent,Option.some.injEq]
    split <;> simp only [ReferenceRecords.failure,success,Except.ok.injEq,reduceCtorEq] <;> grind

end Ecma262.Runtime.TypedSet

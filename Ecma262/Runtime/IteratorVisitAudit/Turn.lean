module

public import Ecma262.Runtime.IteratorVisitAudit.Start

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open DestructuringAudit (cleanup)
open CollectionAbrupt (Published)
open ArrayFrom (guarded guarded_ok guarded_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- α records the accumulator, or Unit for a predicate or procedure.
σ is the actual state of Program.repeatFrom. The index of a visit is a
mathematical integer, represented by counter only when passed to Call. -/
structure Plan (α σ : Type) where
  pack : α → Number → σ
  args : α → Value → Number → List Value
  decide : α → Value → Value → α ⊕ Value
  exhaust : α → Value

namespace Plan

def round (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) : Effect (σ ⊕ Value) :=
  followed (stepValue δ r it) fun
  | none => success (.inr (p.exhaust acc))
  | some v =>
    followed (guarded δ r it (dispatchCall δ cb .undefined (p.args acc v (counter n)))) fun ans =>
    match p.decide acc v ans with
    | .inl more => success (.inl (p.pack more (counter (n+1))))
    | .inr stop => followed (close δ it (.ok stop)) fun result => success (.inr result)

/-- The callback's uncoerced result is recorded even when it is
ignored. In particular each reducer call uses the preceding result. -/
def move (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) (h mid : Heap) (v ans : Value) (next : α) : Prop :=
  ∃ got, stepValue δ r it h got (.ok (some v)) ∧
    dispatchCall δ cb .undefined (p.args acc v (counter n)) got mid (.ok ans) ∧
    p.decide acc v ans = .inl next

def normal (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) (h f : Heap) (value : Value) : Prop :=
  (stepValue δ r it h f (.ok none) ∧ value = p.exhaust acc) ∨
  ∃ got after v ans, stepValue δ r it h got (.ok (some v)) ∧
    dispatchCall δ cb .undefined (p.args acc v (counter n)) got after (.ok ans) ∧
    p.decide acc v ans = .inr value ∧
    (cleanup δ it after f (.ok none) ∨ ∃ obj, cleanup δ it after f (.ok (some (.object obj))))

/-- The step itself can fail without any cleanup. A callback failure
first acquires its identity, whereas a normally selected value is
discarded when cleanup throws or returns a primitive. -/
def failed (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) (h f : Heap) (e : Abrupt) : Prop :=
  stepValue δ r it h f (.error e) ∨
  ∃ got v, stepValue δ r it h got (.ok (some v)) ∧
    ((∃ threw raw prepared reason reply,
      dispatchCall δ cb .undefined (p.args acc v (counter n)) got threw (.error raw) ∧
      Published r threw raw prepared reason ∧ cleanup δ it prepared f reply ∧
      (.error e : Outcome Value) = IteratorRecord.closeDecision (.error reason) reply) ∨
    ∃ after ans stop, dispatchCall δ cb .undefined (p.args acc v (counter n)) got after (.ok ans) ∧
      p.decide acc v ans = .inr stop ∧
      (cleanup δ it after f (.error e) ∨
       ∃ a, cleanup δ it after f (.ok (some a)) ∧ a.kind ≠ .object ∧ e = .fault .typeError))

variable {p : Plan α σ} {δ : Dispatch} {r : Realm} {it : IteratorRecord}
    {cb : Value} {h f : Heap} {n : Nat} {acc : α} {next : σ} {value : Value} {err : Abrupt}

theorem more :
    p.round δ r it cb acc n h f (.ok (.inl next)) ↔
      ∃ v ans a, p.move δ r it cb acc n h f v ans a ∧ next = p.pack a (counter (n+1)) := by
  rw [round,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,rest⟩
    · cases rest.2
    obtain ⟨_,ans,call,after⟩ := followed_ok.mp rest
    cases eq : p.decide acc v ans with
    | inl a =>
      rw [eq] at after
      obtain ⟨rfl,eq'⟩ := after
      exact ⟨v,ans,a,⟨_,take,guarded_ok.mp call,eq⟩,Sum.inl.inj (Except.ok.inj eq')⟩
    | inr result =>
      rw [eq] at after
      obtain ⟨_,_,_,_,bad⟩ := followed_ok.mp after; cases bad
  · rintro ⟨_,_,_,⟨_,take,call,more⟩,rfl⟩
    refine ⟨_,_,take,.inl ⟨_,_,guarded_ok.mpr call,?_⟩⟩
    dsimp only; rw [more]; exact ⟨rfl,rfl⟩

theorem stop :
    p.round δ r it cb acc n h f (.ok (.inr value)) ↔ p.normal δ r it cb acc n h f value := by
  rw [round,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,rest⟩
    · obtain ⟨rfl,eq⟩ := rest
      exact .inl ⟨take,Sum.inr.inj (Except.ok.inj eq)⟩
    obtain ⟨_,ans,call,after⟩ := followed_ok.mp rest
    cases eq : p.decide acc v ans with
    | inl a => rw [eq] at after; cases after.2
    | inr result =>
      rw [eq] at after
      obtain ⟨_,_,closed,rfl,ok⟩ := followed_ok.mp after
      cases ok
      obtain ⟨rfl,cleanup⟩ := normal_ok.mp closed
      exact .inr ⟨_,_,_,_,take,guarded_ok.mp call,eq,cleanup⟩
  · rintro (⟨take,rfl⟩|⟨_,_,_,_,take,call,eq,success⟩)
    · exact ⟨_,_,take,rfl,rfl⟩
    · refine ⟨_,_,take,.inl ⟨_,_,guarded_ok.mpr call,?_⟩⟩
      dsimp only; rw [eq]
      exact .inl ⟨_,_,normal_ok.mpr ⟨rfl,success⟩,rfl,rfl⟩

theorem abrupt :
    p.round δ r it cb acc n h f (.error err) ↔ p.failed δ r it cb acc n h f err := by
  rw [round,followed_error,failed]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_|v,take,rest⟩
    · cases rest.2
    refine ⟨_,_,take,?_⟩
    rcases followed_error.mp rest with bad|⟨_,ans,call,after⟩
    · obtain ⟨_,_,_,_,threw,pub,reply,closed,eq⟩ := guarded_error.mp bad
      change run δ (ZipAudit.closing r it) _ _ _ at closed
      rw [run_cleanup] at closed
      exact .inl ⟨_,_,_,_,_,threw,pub,closed,eq⟩
    · cases eq : p.decide acc v ans with
      | inl a => rw [eq] at after; cases after.2
      | inr result =>
        rw [eq] at after
        rcases followed_error.mp after with bad|⟨_,_,_,_,false⟩
        · exact .inr ⟨_,_,_,guarded_ok.mp call,eq,normal_error.mp bad⟩
        · cases false
  · rintro ⟨_,_,take,bad|⟨_,_,_,call,eq,closed⟩⟩
    · obtain ⟨_,_,_,_,_,threw,pub,cleanup,decision⟩ := bad
      rw [←run_cleanup (r := r)] at cleanup
      exact ⟨_,_,take,.inr ⟨_,guarded_error.mpr ⟨_,_,_,_,threw,pub,_,cleanup,decision⟩,rfl⟩⟩
    · refine ⟨_,_,take,.inl ⟨_,_,guarded_ok.mpr call,?_⟩⟩
      dsimp only; rw [eq]; exact .inr ⟨_,normal_error.mpr closed,rfl⟩

end Plan
end Ecma262.Runtime.IteratorVisitAudit

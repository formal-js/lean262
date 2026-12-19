module

public import Ecma262.Runtime.IteratorTransformAudit.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ArgumentAudit (stepValue iteratorFrom)
open CollectionAbrupt (Prefix)
open LazyFn (Yield)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A handoff either consumes a pending method to open its object, or
discards a completed iterator. It never reads the source's iterator
property again, and never leaves two iterators active at once. -/
inductive Handoff (δ : Dispatch) (r : Realm) : Heap → Queue → Heap → Queue → Prop
  | opened {x : LazyIterable}
      (read : iteratorFrom δ (.object x.iterable) x.openMethod h f (.ok it)) :
      Handoff δ r h (x :: rest,none) f (rest,some it)
  | done (read : stepValue δ r it h f (.ok none)) :
      Handoff δ r h (xs,some it) f (xs,none)

variable {δ : Dispatch} {r : Realm} {xs : List LazyIterable} {h f : Heap}
    {active : Option IteratorRecord} {state : LazyState} {x : Value}
    {err : Abrupt} {t : Queue}

def remaining (q : Queue) := 2*q.1.length + q.2.toList.length

theorem decreases {s t : Queue} (step : Handoff δ r h s f t) :
    remaining s = remaining t + 1 := by
  cases step <;> simp [remaining] <;> omega

theorem suffix {s t : Queue} (steps : Prefix (Handoff δ r) h s f t) :
    t.1.IsSuffix s.1 ∧ remaining t ≤ remaining s := by
  induction steps with
  | nil => exact ⟨⟨[],rfl⟩,Nat.le_refl _⟩
  | more step _ ih =>
    obtain ⟨part,le⟩ := ih
    refine ⟨part.trans ?_,by rw [decreases step]; omega⟩
    cases step with
    | opened _ => exact ⟨[_],rfl⟩
    | done _ => exact ⟨[],rfl⟩

private theorem next (s : Queue) (h f : Heap) (q : Queue) :
    advance δ r s h f (.ok (.inl q)) ↔ ∃ t, Handoff δ r h s f t ∧ q = t := by
  rcases s with ⟨_|⟨x,xs⟩,_|inner⟩
  · constructor
    · intro run; cases run.2
    · rintro ⟨_,step,_⟩; cases step
  case cons.none =>
    rw [advance,followed_ok]
    constructor
    · rintro ⟨_,_,read,rfl,eq⟩; cases eq
      exact ⟨_,.opened read,rfl⟩
    · rintro ⟨_,step,rfl⟩; cases step with
      | opened read => exact ⟨_,_,read,rfl,rfl⟩
  all_goals
    rw [advance,followed_ok]
    constructor
    · rintro ⟨_,_|v,read,rest⟩
      · obtain ⟨rfl,eq⟩ := rest; cases eq
        exact ⟨_,.done read,rfl⟩
      · cases rest.2
    · rintro ⟨_,step,rfl⟩; cases step with
      | done read => exact ⟨_,none,read,rfl,rfl⟩

theorem concat_trace {out : Outcome Yield} :
    Runs δ h (lazyStep r (.concat xs active)) f out ↔
      ∃ mid t, Prefix (Handoff δ r) h (xs,active) mid t ∧ exit (advance δ r) t mid f out := by
  change run _ _ _ _ _ ↔ _
  rw [run_advance]
  exact trace (project := id) (s := (xs,active)) next

private theorem emitted :
    exit (advance δ r) t h f (.ok (some (x,state))) ↔
    ∃ inner, t.2 = some inner ∧ stepValue δ r inner h f (.ok (some x)) ∧
      state = .concat t.1 t.2 := by
  change advance _ _ _ _ _ (.ok (.inr _)) ↔ _
  rcases t with ⟨xs,_|inner⟩
  · constructor
    · intro run
      cases xs with
      | nil => cases run.2
      | cons => obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp run; cases eq
    · rintro ⟨_,eq,_⟩; cases eq
  · rw [advance,followed_ok]
    constructor
    · rintro ⟨_,_|v,read,rest⟩
      · cases rest.2
      · obtain ⟨rfl,eq⟩ := rest; cases eq
        exact ⟨_,rfl,read,rfl⟩
    · rintro ⟨_,eq,read,rfl⟩; cases eq
      exact ⟨_,some x,read,rfl,rfl⟩

theorem concat_yield :
    Runs δ h (lazyStep r (.concat xs active)) f (.ok (some (x,state))) ↔
      ∃ mid t, Prefix (Handoff δ r) h (xs,active) mid t ∧
        ∃ inner, t.2 = some inner ∧ stepValue δ r inner mid f (.ok (some x)) ∧
          state = .concat t.1 t.2 := by
  simp only [concat_trace,emitted]

private theorem finished :
    exit (advance δ r) t h f (.ok none) ↔ t = ([],none) ∧ f = h := by
  change advance _ _ _ _ _ (.ok (.inr _)) ↔ _
  constructor
  · intro run
    rcases t with ⟨xs,_|inner⟩
    · cases xs with
      | nil => exact ⟨rfl,run.1⟩
      | cons => obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp run; cases eq
    · rw [advance] at run
      obtain ⟨_,_|v,_,rest⟩ := followed_ok.mp run <;> cases rest.2
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem concat_exhausted :
    Runs δ h (lazyStep r (.concat xs active)) f (.ok none) ↔
      Prefix (Handoff δ r) h (xs,active) f ([],none) := by
  simp only [concat_trace,finished]
  constructor
  · rintro ⟨_,_,steps,rfl,rfl⟩; exact steps
  · exact fun steps => ⟨_,_,steps,rfl,rfl⟩

def concatFailure (δ : Dispatch) (r : Realm) (t : Queue) (h f : Heap) (err : Abrupt) :=
  match t with
  | ([],none) => False
  | (x::_,none) => iteratorFrom δ (.object x.iterable) x.openMethod h f (.error err)
  | (_,some it) => stepValue δ r it h f (.error err)

private theorem fault :
    exit (advance δ r) t h f (.error err) ↔ concatFailure δ r t h f err := by
  change advance _ _ _ _ _ (.error _) ↔ _
  rcases t with ⟨xs,_|inner⟩
  · cases xs <;> simp [concatFailure,advance,success,followed_error]
  · rw [advance,followed_error,concatFailure]
    constructor
    · rintro (bad|⟨_,_|v,_,rest⟩)
      · exact bad
      all_goals cases rest.2
    · exact Or.inl

theorem concat_error :
    Runs δ h (lazyStep r (.concat xs active)) f (.error err) ↔
      ∃ mid t, Prefix (Handoff δ r) h (xs,active) mid t ∧
        concatFailure δ r t mid f err := by
  simp only [concat_trace,fault]

end Ecma262.Runtime.IteratorTransformAudit

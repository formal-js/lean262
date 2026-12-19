module

public import Ecma262.Runtime.IteratorTransformAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ObjectGrouping (collect Drain)
open CollectionAbrupt (Prefix)
open IteratorVisitAudit (counter counter_succ counter_zero)
open LazyFn (Yield resumeCounter)

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1800000

/-- Lift a finite run to an unbounded mathematical state. The projection
to machine states need not be injective (counter saturation). -/
def exit (turn : σ → Effect (σ ⊕ β)) (s : σ) : Effect β := fun h z out =>
  turn s h z (out.map Sum.inr)

theorem trace {turn : σ → Effect (σ ⊕ β)} {project : τ → σ}
    {advance : Heap → τ → Heap → τ → Prop}
    (next : ∀ s h f x, turn (project s) h f (.ok (.inl x)) ↔
      ∃ t, advance h s f t ∧ x = project t)
    {s : τ} {h f : Heap} {out : Outcome β} :
    collect turn (project s) h f out ↔
      ∃ mid t, Prefix advance h s mid t ∧ exit turn (project t) mid f out := by
  constructor
  · intro seen
    change Drain turn h (project s) f out at seen
    generalize eq : project s = a at seen
    induction seen generalizing s with
    | done stop => cases eq; exact ⟨_,_,.nil,stop⟩
    | failed bad => cases eq; exact ⟨_,_,.nil,bad⟩
    | advance step _ ih =>
      rw [← eq] at step
      obtain ⟨t,moved,rfl⟩ := (next _ _ _ _).mp step
      obtain ⟨_,_,more,last⟩ := ih rfl
      exact ⟨_,_,.more moved more,last⟩
  · rintro ⟨mid,t,prior,last⟩
    induction prior with
    | nil =>
      cases out
      · exact Drain.failed last
      · exact Drain.done last
    | more step _ ih =>
      exact Drain.advance ((next _ _ _ _).mpr ⟨_,step,rfl⟩) (ih last)

def previous : Nat → Option Number
  | 0 => none
  | i+1 => some (counter i)

theorem resumed (i : Nat) : resumeCounter (previous i) = counter i := by
  cases i
  · exact counter_zero.symm
  · exact counter_succ _

/-- A completed source step followed by one successful callback,
including all its heap effects and the actual two arguments. -/
def tested (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (i : Nat) (h f : Heap) (v answer : Value) : Prop :=
  ∃ mid, ArgumentAudit.stepValue δ r it h mid (.ok (some v)) ∧
    dispatchCall δ fn .undefined [v,.number (counter i)] mid f (.ok answer)

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {fn x : Value}
    {i : Nat} {h f : Heap} {state : LazyState}

theorem map_yield :
    Runs δ h (lazyStep r (.map it fn (previous i))) f (.ok (some (x,state))) ↔
      (∃ v, tested δ r it fn i h f v x) ∧ state = .map it fn (previous (i+1)) := by
  change run _ _ _ _ _ ↔ _
  rw [run_map,resumed,mapped,followed_ok]
  constructor
  · rintro ⟨_,_|v,got,next⟩
    · cases next.2
    · obtain ⟨_,answer,call,rfl,eq⟩ := followed_ok.mp next
      cases eq
      exact ⟨⟨_,_,got,ArrayFrom.guarded_ok.mp call⟩,rfl⟩
  · rintro ⟨⟨v,mid,got,call⟩,rfl⟩
    exact ⟨_,some v,got,.inl ⟨_,_,ArrayFrom.guarded_ok.mpr call,rfl,rfl⟩⟩

theorem map_exhausted :
    Runs δ h (lazyStep r (.map it fn (previous i))) f (.ok none) ↔
      ArgumentAudit.stepValue δ r it h f (.ok none) := by
  change run _ _ _ _ _ ↔ _
  rw [run_map,mapped,followed_ok]
  constructor
  · rintro ⟨_,_|v,got,next⟩
    · obtain ⟨rfl,_⟩ := next; exact got
    · obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp next; cases eq
  · intro got; exact ⟨_,none,got,rfl,rfl⟩

end Ecma262.Runtime.IteratorTransformAudit

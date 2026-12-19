module

public import Ecma262.Runtime.ArrayFrom.Iterator
public import Ecma262.Runtime.ReflectAuditEffects
public import Ecma262.Runtime.SubstitutionAudit.Order
public import Ecma262.Runtime.IteratorAbrupt
public import Ecma262.Runtime.FromEntries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open ArrayFrom (close guarded close_failed close_throw guarded_ok guarded_error)
open CollectionAbrupt (Published)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {it : IteratorRecord}

/-- Effect traces of the entry and grouping loops. No fixed bound on the
number of turns is imposed by this relation. -/
inductive Drain (turn : σ → Effect (σ ⊕ β)) :
    Heap → σ → Heap → Outcome β → Prop where
  | done {h final : Heap} {s : σ} {v : β}
      (stop : turn s h final (.ok (.inr v))) : Drain turn h s final (.ok v)
  | failed {h final : Heap} {s : σ}
      (bad : turn s h final (.error e)) : Drain turn h s final (.error e)
  | advance {h mid final : Heap} {s next : σ}
      (step : turn s h mid (.ok (.inl next)))
      (rest : Drain turn mid next final out) : Drain turn h s final out

def collect (turn : σ → Effect (σ ⊕ β)) (s : σ) : Effect β := fun h => Drain turn h s

theorem run_collect {body : σ → Program (σ ⊕ β)} {turn : σ → Effect (σ ⊕ β)}
    (s : σ) (same : ∀ x, run δ (body x) = turn x) :
    run δ (Program.repeatFrom s body) = collect turn s := by
  funext h final out
  apply propext
  change Runs δ _ _ _ _ ↔ Drain turn h s final out
  rw [Conventions.repeat_iff]
  have transfer {i h final out} : Runs δ h (body i) final out ↔ turn i h final out := by
    rw [← same]; rfl
  constructor
  · exact EnvironmentRecords.iterate (Drain turn)
      (fun act => .done (transfer.mp act)) (fun act => .failed (transfer.mp act))
      (fun act => .advance (transfer.mp act))
  · intro drain
    induction drain with
    | done act => exact .stop (transfer.mpr act)
    | failed act => exact .abrupt (transfer.mpr act)
    | advance act _ ih => exact .more (transfer.mpr act) ih

private theorem after_failure {raw : Abrupt} {out : Outcome α} :
    IteratorAbrupt.After δ r it h final out (.error raw) ↔
    ∃ prepared reason, Published r h raw prepared reason ∧
      close δ r it reason prepared final out := by
  cases raw with
  | thrown v =>
    simp only [Published,IteratorAbrupt.After]
    constructor
    · rintro ⟨eq,ans,work⟩
      exact ⟨_,_,⟨rfl,rfl⟩,close_throw.mpr ⟨⟨ans,work⟩,eq⟩⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,act⟩
      exact (close_throw.mp act).symm
  | fault e =>
    constructor
    · rintro ⟨obj,free,eq,ans,act⟩
      exact ⟨_,_,⟨obj,free,rfl,rfl⟩,close_throw.mpr ⟨⟨ans,act⟩,eq⟩⟩
    · rintro ⟨_,_,⟨obj,free,rfl,rfl⟩,act⟩
      exact ⟨obj,free,(close_throw.mp act).2,(close_throw.mp act).1⟩
  | returned v =>
    rw [IteratorAbrupt.After]
    change run δ _ h final out ↔ _
    rw [ArrayFrom.run_close]
    exact ⟨fun act => ⟨_,_,⟨rfl,rfl⟩,act⟩,by rintro ⟨_,_,⟨rfl,rfl⟩,act⟩; exact act⟩

/-- Both loops use IfAbruptCloseIterator directly. A fault from the body
is materialized before looking up return, and the originating throw takes
precedence over the cleanup outcome. -/
theorem run_guard {p : Program α} :
    run δ (it.onAbrupt r p) = guarded δ r it (run δ p) := by
  funext h final out
  apply propext
  change Runs δ _ _ _ _ ↔ _
  rw [IteratorAbrupt.on_abrupt]
  cases out with
  | ok x =>
    rw [guarded_ok]
    constructor
    · rintro ⟨_,e|v,work,after⟩
      · obtain ⟨_,_,_,closing⟩ := after_failure.mp after
        obtain ⟨_,eq⟩ := close_failed closing
        contradiction
      · obtain ⟨rfl,eq⟩ := after
        cases eq; exact work
    · exact fun work => ⟨_,.ok x,work,rfl,rfl⟩
  | error e =>
    rw [guarded_error]
    constructor
    · rintro ⟨_,raw|v,work,after⟩
      · obtain ⟨_,_,pub,act⟩ := after_failure.mp after
        exact ⟨_,_,_,_,work,pub,act⟩
      · cases after.2
    · rintro ⟨_,raw,_,_,work,pub,act⟩
      exact ⟨_,.error raw,work,after_failure.mpr ⟨_,_,pub,act⟩⟩

end Ecma262.Runtime.ObjectGrouping

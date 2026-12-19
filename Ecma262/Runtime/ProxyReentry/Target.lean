module

public import Ecma262.Runtime.ProxyReentry.Snapshots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

open InvariantAudit.Inherited (OrdinaryAt)
variable {δ : Dispatch} {c : Cell} {es : List Event}

/-- All direct calls to the target use the identity captured on entry.
The same is true of the target argument to a trap, even after an
arbitrary lookup or argument preparation. -/
def matchesTarget {α : Type} (t : ObjectId) (op : Phase α) :=
  (∀ j, source op = some j → j = t) ∧
    match op with
    | .callback trap _ => trap.target = t
    | _ => True

def fixed {α : Type} (t : ObjectId) : Order α → Prop
  | .op op => matchesTarget t op
  | .seq p k => fixed t p ∧ ∀ x, fixed t (k x)
  | .ret _ | .reject => True

theorem Path.fixed {prog : Order α} {out : Outcome α} (run : Path act prog h f out es)
    (yes : fixed t prog) : ∀ e ∈ es, matchesTarget t e.phase := by
  induction run with
  | done | fault => simp
  | run =>
    intro e mem
    cases List.mem_singleton.mp mem
    exact yes
  | next _ _ left right =>
    rw [ProxyReentry.fixed] at yes
    intro e mem
    rcases List.mem_append.mp mem with front|back
    · exact left yes.1 e front
    exact right (yes.2 _) e back
  | stop _ ih => exact ih yes.1

private theorem choice (q : Prop) [Decidable q] (l r : Order α) (left : fixed t l)
    (right : fixed t r) : fixed t (if q then l else r) := by split <;> assumption

private theorem guarded (q : Prop) [Decidable q] (x : α) :
    fixed t (guard q x) := choice _ _ _ True.intro True.intro

private theorem scan_fixed (t : ObjectId) (ks : List Key) : fixed t (scan t ks) := by
  induction ks with
  | nil => exact True.intro
  | cons k ks ih => simp [scan,fixed,ih,matchesTarget,source]

private theorem hide_fixed (t : ObjectId) (k : Key) : fixed t (conceal t k) := by
  refine ⟨⟨fun _ eq => (Option.some.inj eq).symm,True.intro⟩,?_⟩
  rintro (_|⟨_,_,_|_⟩) <;> simp [fixed,matchesTarget,source,guarded]

private theorem stable_fixed (t : ObjectId) (proto : Option ObjectId) : fixed t (stable t proto) := by
  refine ⟨⟨fun _ eq => (Option.some.inj eq).symm,True.intro⟩,?_⟩
  rintro (_|_) <;> simp [fixed,matchesTarget,source,guarded]

private theorem fixed_branch {q : Prop} [Decidable q] {l r : Order α} :
    fixed t (if q then l else r) ↔ (if q then fixed t l else fixed t r) := by split <;> rfl

theorem validation_fixed (a : Trap) (v : Value) (m : Method α) : fixed a.target (validate a v m) := by
  cases m <;> simp [validate,fixed,fixed_branch,matchesTarget,source,stable_fixed,guarded,hide_fixed,
    compare,scan_fixed]
  all_goals cases v <;> simp [fixed,stable_fixed,hide_fixed,matchesTarget,source,guarded]

theorem order_fixed (r : Realm) (t u : ObjectId) (name : Key) (m : Method α) :
    fixed t (order r t u name m) := by
  refine ⟨⟨fun _ bad => by contradiction,True.intro⟩,?_⟩
  rintro (_|fn)
  · exact ⟨fun _ eq => (Option.some.inj eq).symm,True.intro⟩
  refine ⟨?_,fun args => ⟨⟨fun _ bad => by contradiction,rfl⟩,
    fun v => validation_fixed ⟨_,_,_,_⟩ v m⟩⟩
  cases m <;> simp [prepare,fixed,matchesTarget,source]

theorem Path.commitments {r : Realm} {name : Key} (coherent : Coherent s)
    (path : Path (execute δ) (order r t u name m) h f (.ok x) es)
    (found : h.objects t = some c) (facts : Records s c.base)
    (localDispatch : ∀ e ∈ es, source e.phase = some t → ∃ z, OrdinaryAt δ e.before t z)
    (changes : ∀ e ∈ es, Keeps t e.before e.after) : Fits s m x := by
  apply path.from_transitions coherent
  intro e mem j relevant
  cases (path.fixed (order_fixed _ _ _ _ _) _ mem).1 j relevant
  exact ⟨⟨c,found,facts⟩,localDispatch _ mem relevant,changes⟩
end Ecma262.Runtime.ProxyReentry

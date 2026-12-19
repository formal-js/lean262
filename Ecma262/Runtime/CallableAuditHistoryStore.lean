module

public import Ecma262.Runtime.CallableAuditMutation

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

/-- An assignment or delete may erase an accessor, or shadow one
on a prototype. Neither operation adds an accessor to an old object.
Existing closures keep their environment and prototype links. -/
structure Restricts (before after : Ordinary) : Prop where
  parent : after.prototype = before.prototype
  callbacks : ∀ k g s e b, after.own k = some ⟨.accessor g s,e,b⟩ →
    before.own k = some ⟨.accessor g s,e,b⟩

theorem Restricts.refl (u : Ordinary) : Restricts u u := ⟨rfl,fun _ _ _ _ _ hit => hit⟩

theorem Restricts.trans {u v w : Ordinary} (x : Restricts u v) (y : Restricts v w) :
    Restricts u w :=
  ⟨y.parent.trans x.parent,fun _ _ _ _ _ hit => x.callbacks _ _ _ _ _ (y.callbacks _ _ _ _ _ hit)⟩

structure Move (h f : Heap) : Prop where
  change : Inherited.Change h f
  bases : ∀ i u, h.objects i = some u → ∃ v, f.objects i = some {u with base := v} ∧ Restricts u.base v
  envs : ∀ i env, h.envs i = some env → f.envs i = some env

theorem Move.trans (x : Move h t) (y : Move t f) : Move h f := by
  refine ⟨x.change.trans y.change,?_,fun _ _ hit => y.envs _ _ (x.envs _ _ hit)⟩
  intro i u live
  obtain ⟨_,next,prev⟩ := x.bases _ _ live
  obtain ⟨_,last,more⟩ := y.bases _ _ next
  exact ⟨_,last,prev.trans more⟩

theorem Move.grow (ext : Callable.Extends h f)
    (envs : ∀ i env, h.envs i = some env → f.envs i = some env) : Move h f :=
  ⟨.grow ext,fun _ u hit => ⟨u.base,ext _ _ hit,.refl _⟩,envs⟩

theorem Move.refl (h : Heap) : Move h h := .grow (.refl _) (fun _ _ x => x)

theorem Move.setup (fresh : h.envs id = none) (free : h.objects it = none) :
    Move h (afterSetup h home fn slots args id it) := by
  apply Move.grow (setup_fresh free)
  intro j env hit
  have different : j ≠ id := by rintro rfl;rw [fresh] at hit;contradiction
  exact (EnvironmentRecords.elsewhere different).trans hit

theorem Move.saved {pair : Bool × Ordinary} (hit : h.objects i = some c)
    (change : Inherited.Change h (h.set i {c with base := pair.2}))
    (base : Restricts c.base pair.2) : Move h (Inherited.saved h i c pair) := by
  unfold Inherited.saved
  split
  · refine ⟨change,?_,fun _ _ eq => eq⟩
    intro j obj live
    by_cases same : j = i
    · subst j;rw [hit] at live;cases live
      exact ⟨_,by simp [Heap.set],base⟩
    exact ⟨obj.base,by simp [Heap.set,same,live],.refl _⟩
  exact .refl _

theorem Move.delete (hit : h.objects i = some c) (key : Key) :
    Move h (Inherited.saved h i c (c.base.delete key)) := by
  apply Move.saved hit (.delete hit _)
  unfold Ordinary.delete
  split
  · exact .refl _
  split
  · refine ⟨rfl,?_⟩
    intro k _ _ _ _ got
    simp [Ordinary.remove] at got
    exact got.2
  exact .refl _

theorem Move.write (hit : h.objects i = some c) (key : Key)
    (value : Value) (w e b : Option Bool) :
    let d : Descriptor := ⟨.data (some value) w,e,b⟩
    Move h (Inherited.saved h i c (c.base.defineOwnProperty key d)) := by
  intro d
  apply Move.saved hit (.define (d := d) hit key True.intro)
  unfold Ordinary.defineOwnProperty
  split
  · exact .refl _
  next a accepted =>
    refine ⟨rfl,?_⟩
    intro k g s yes cfg got
    by_cases same : k = key
    · subst k
      simp [Ordinary.put] at got
      subst a
      unfold Descriptor.validate at accepted
      split at accepted
      all_goals split at accepted
      all_goals first | contradiction | skip
      all_goals
        simp [d,Descriptor.complete,Descriptor.merge,Descriptor.applyFields] at accepted
      split at accepted <;> grind
    simpa [Ordinary.put,same] using got

end Ecma262.Runtime.CallableAudit.Nested

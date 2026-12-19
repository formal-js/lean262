module

public import Ecma262.Runtime.TemplateAudit.History
public import Ecma262.Runtime.ArrayInstances
public import Ecma262.Runtime.LiteralBounds.Proofs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ArrayInstances

variable {δ : Dispatch} {r : Realm} {site : TemplateSite} {parts : List TemplatePart}
  {h mid final : Heap} {obj raw : ObjectId} {out : Outcome ObjectId}

def publish (h : Heap) (r : Realm) (site : TemplateSite) (obj : ObjectId) : Heap :=
  {h with templates := fun i s =>
    if i = r.identity ∧ s = site then some obj else h.templates i s}

theorem published (h r site obj) :
    (publish h r site obj).templates r.identity site = some obj := by simp [publish]

theorem elsewhere {id : Nat} (h r site obj) (diff : id ≠ r.identity ∨ other ≠ site) :
    (publish h r site obj).templates id other = h.templates id other := by
  rcases diff with d|d <;> simp [publish,d]

private def law (h final : Heap) {α : Type} (op : Command α) (resp : Outcome α) : Prop :=
  match op with
  | .templateObject r t => final = h ∧ resp = .ok (h.templates r.identity t)
  | .cacheTemplate r t o => h.templates r.identity t = none ∧
      final = publish h r t o ∧ resp = .ok ()
  | _ => True

private theorem command {op : Command α} {resp : Outcome α} (run : Executes δ h op final resp) :
    law h final op resp := by
  cases run <;> try exact True.intro
  · exact ⟨rfl,rfl⟩
  · exact ⟨by assumption,rfl,rfl⟩

/-- Exhaustive inversion, including runs ending abruptly. On a hit
the two arrays are not re-created and no string conversion is needed. -/
theorem hit (seen : h.templates r.identity site = some obj) :
    Runs δ h (getTemplateObject r site parts) final out ↔ final = h ∧ out = .ok obj := by
  constructor
  · intro run
    cases run with
    | step effect rest =>
      obtain ⟨rfl,rfl⟩ := command effect
      rw [seen] at rest
      exact done_iff.mp rest
  · rintro ⟨rfl,rfl⟩
    refine .step .templateObject ?_
    rw [seen]
    exact .done

theorem literal_hit (seen : h.templates r.identity site = some obj) :
    Runs δ h (LiteralBounds.getTemplateObject r site literal) final out ↔
      final = h ∧ out = .ok obj := by
  constructor
  · intro run
    cases run with
    | step effect rest =>
      obtain ⟨rfl,rfl⟩ := command effect
      rw [seen] at rest
      exact done_iff.mp rest
  · rintro ⟨rfl,rfl⟩; exact LiteralBounds.tagged_hit seen

def pair (h : Heap) (r : Realm) (n : Nat) (obj raw : ObjectId) :=
  (h.set obj (initial r n)).set raw (initial r n)

theorem second_fresh (h : Heap) (r : Realm) (n : Nat) (obj raw : ObjectId) :
    (h.set obj (initial r n)).objects raw = none ↔ raw ≠ obj ∧ h.objects raw = none := by
  by_cases eq : raw = obj <;> simp [Heap.set,eq]

/-- In a general dispatch the initializer is exposed as its own program.
Its abrupt result, if any, bypasses the cache command. Both ArrayCreate
steps use fresh and distinct identities and the same intrinsic prototype. -/
theorem miss (empty : h.templates r.identity site = none) (bound : parts.length < 2^32) :
    Runs δ h (getTemplateObject r site parts) final out ↔
      ∃ template raw, h.objects template = none ∧ raw ≠ template ∧ h.objects raw = none ∧
      let start := pair h r parts.length template raw
      (∃ ready, Runs δ start (initializeTemplate template raw parts) ready (.ok ()) ∧
        ready.templates r.identity site = none ∧ final = publish ready r site template ∧
        out = .ok template) ∨
      (∃ err, Runs δ start (initializeTemplate template raw parts) final (.error err) ∧
        out = .error err) := by
  constructor
  · intro run
    cases run with
    | step effect rest =>
      obtain ⟨rfl,rfl⟩ := command effect
      rw [empty] at rest
      dsimp only [Program.bind] at rest
      obtain ⟨_,_,one,two⟩ := Conventions.steps_iff.mp rest
      rw [create_iff,ite_eq_left bound] at one
      obtain ⟨obj,fresh,rfl,rfl⟩ := one
      obtain ⟨_,_,two,next⟩ := Conventions.steps_iff.mp two
      rw [create_iff,ite_eq_left bound] at two
      obtain ⟨raw,other,rfl,rfl⟩ := two
      obtain ⟨ne,free⟩ := (second_fresh _ _ _ _ _).mp other
      refine ⟨obj,raw,fresh,ne,free,?_⟩
      rcases Conventions.question_iff.mp next with ⟨ready,_,init,cache⟩|err
      · cases cache with
        | step effect rest =>
          obtain ⟨absent,rfl,rfl⟩ := command effect
          cases rest
          exact .inl ⟨_,init,absent,rfl,rfl⟩
      · exact .inr err
  · rintro ⟨obj,raw,fresh,ne,free,rest⟩
    refine .step .templateObject ?_
    rw [empty]
    apply Runs.bind_normal ((create_iff.mpr ((ite_eq_left bound).mpr ⟨obj,fresh,rfl,rfl⟩)) :
      Runs δ h (arrayCreate r parts.length) _ (.ok obj))
    have other := (second_fresh h r parts.length obj raw).mpr ⟨ne,free⟩
    apply Runs.bind_normal ((create_iff.mpr ((ite_eq_left bound).mpr ⟨raw,other,rfl,rfl⟩)) :
      Runs δ _ (arrayCreate r parts.length) _ (.ok raw))
    rcases rest with ⟨ready,init,absent,rfl,rfl⟩|err
    · exact Runs.bind_normal init (.step (.cacheTemplate absent) .done)
    · exact Conventions.question_iff.mpr (.inr err)

theorem pair_live (ne : raw ≠ obj) :
    (pair h r n obj raw).objects obj = some (initial r n) := by
  simp [pair,Heap.set,Ne.symm ne]

theorem obtained (ran : Runs δ h (getTemplateObject r site parts) final (.ok obj)) :
    final.templates r.identity site = some obj ∧
      (h.templates r.identity site = some obj ∧ final = h ∨
        h.templates r.identity site = none ∧ h.objects obj = none ∧
          ∃ cell, final.objects obj = some cell) := by
  cases present : h.templates r.identity site with
  | some id =>
    obtain ⟨rfl,eq⟩ := (hit present).mp ran
    cases eq
    exact ⟨present,.inl ⟨rfl,rfl⟩⟩
  | none =>
    by_cases bound : parts.length < 2^32
    · obtain ⟨a,b,free,ne,_,step⟩ := (miss present bound).mp ran
      rcases step with ⟨ready,init,_,rfl,eq⟩|⟨_,_,eq⟩
      · cases eq
        exact ⟨published ..,.inr ⟨rfl,free,(history init).live (pair_live ne)⟩⟩
      · contradiction
    · cases ran with
      | step effect next =>
        obtain ⟨rfl,rfl⟩ := command effect
        rw [present] at next
        dsimp only [Program.bind] at next
        obtain ⟨_,_,one,tail⟩ := Conventions.steps_iff.mp next
        rw [create_iff,ite_eq_right bound] at one
        obtain ⟨rfl,rfl⟩ := one
        cases tail

/-- The intervening program and its outcome are arbitrary. The realm
registration excludes resetting an uninitialized realm's cache. -/
theorem reuse (registered : h.realms r.identity = some r)
    (first : Runs δ h (getTemplateObject r site parts) mid (.ok obj))
    (between : Runs δ mid p next result) :
    Runs δ next (getTemplateObject r site otherParts) final out ↔
      final = next ∧ out = .ok obj :=
  hit ((history between).cached ((history first).realms registered) (obtained first).1)

theorem distinct_on_miss (live : h.objects old = some cell)
    (empty : h.templates r.identity site = none)
    (ran : Runs δ h (getTemplateObject r site parts) final (.ok obj)) :
    obj ≠ old := by
  rcases (obtained ran).2 with ⟨hit,_⟩ | ⟨_,fresh,_⟩
  · rw [empty] at hit; contradiction
  · rintro rfl; rw [live] at fresh; contradiction

end Ecma262.Runtime.TemplateAudit

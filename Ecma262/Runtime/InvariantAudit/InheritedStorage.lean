module

public import Ecma262.Runtime.InvariantAudit.Callable

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Inherited
open Invariants Callable
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger} {k : Key} {p : Property} {d : Descriptor}

/-- A heap-dependent requirement on getter/setter identities. There is
no restriction on which prototypes a target can inherit from. -/
def Full (h : Heap) (b : Ordinary) := ∀ k p, b.own k = some p → populated h p

def Targets (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (h : Heap) :=
  ∀ i, P i → ∃ u, h.objects i = some u ∧ Callable.Kind opts u ∧ Full h u.base

theorem Targets.atObject (z : Targets opts P h) (mem : P o) (live : h.objects o = some c) :
    Callable.Kind opts c ∧ Full h c.base := by
  obtain ⟨_,f,rest⟩ := z o mem
  rw [live] at f;cases f;exact rest

theorem Full.of_clean (clear : Clean c.base) : Full h c.base :=
  fun _ _ live => clean_populated _ (clear _ _ live)

/-- The proof tracks preserved cells even when they are outside the
selected set. In particular, an accessor may refer to its own target. -/
def Change (h f : Heap) :=
  ∀ i u, h.objects i = some u →
    ∃ b, f.objects i = some {u with base := b} ∧ Preserves u.base b ∧ (Full h u.base → Full f b)

theorem Change.trans (a : Change h f) (b : Change f g) : Change h g := by
  intro i u live
  obtain ⟨_,old,x,full⟩ := a _ _ live
  obtain ⟨_,last,y,next⟩ := b _ _ old
  exact ⟨_,last,x.trans y,fun ok => next (full ok)⟩

theorem Change.forward (move : Change h f) : ordinaryTransition h f := by
  intro _ _ live _
  obtain ⟨_,next,pres,_⟩ := move _ _ live
  exact ⟨_,next,rfl,pres⟩

theorem Change.targets (move : Change h f) (z : Targets opts P h) : Targets opts P f := by
  intro i mem
  obtain ⟨u,live,kind,full⟩ := z i mem
  obtain ⟨_,next,_,transfer⟩ := move _ _ live
  exact ⟨_,next,kind.update _,transfer full⟩

private def Retains (h f : Heap) := ∀ i u, h.objects i = some u →
  ∃ v, f.objects i = some v ∧ v.callable = u.callable

private theorem transfer (keeps : Retains h f) (ok : Full h b) : Full f b := by
  have transport {a} (old : callable h a) : callable f a := by
    intro i test
    obtain ⟨_,found,yes⟩ := old i test
    obtain ⟨_,next,agree⟩ := keeps _ _ found
    exact ⟨_,next,agree.trans yes⟩
  intro k p hit
  have old := ok k p hit
  unfold populated at old ⊢
  cases eq : p.fields <;> rw [eq] at old
  · trivial
  exact ⟨transport old.1,transport old.2⟩

theorem Change.grow (ext : Extends h f) : Change h f :=
  fun i u live => ⟨u.base,ext i u live,.refl _,transfer (fun _ _ hit => ⟨_,ext _ _ hit,rfl⟩)⟩

theorem Change.refl (h : Heap) : Change h h := .grow (.refl _)

theorem Change.update (live : h.objects o = some c) (pres : Preserves c.base b)
    (ok : Full h c.base → Full h b) : Change h (h.set o {c with base := b}) := by
  have keeps : Retains h (h.set o {c with base := b}) := by
    intro i u found
    by_cases same : i = o
    · subst i;rw [live] at found;cases found
      exact ⟨{c with base := b},by simp [Heap.set],rfl⟩
    exact ⟨u,by simp [Heap.set,same,found],rfl⟩
  intro i u found
  by_cases same : i = o
  · subst i;rw [live] at found;cases found
    exact ⟨b,by simp [Heap.set],pres,fun before => transfer keeps (ok before)⟩
  exact ⟨u.base,by simp [Heap.set,same,found],.refl _,transfer keeps⟩

theorem Change.define (live : h.objects o = some c) (key : Key) (ok : descriptorInput h d) :
    Change h (h.set o {c with base := (c.base.defineOwnProperty key d).2}) := by
  apply Change.update live (preserves_define ..)
  intro full j p hit
  unfold Ordinary.defineOwnProperty at hit
  split at hit
  · exact full _ _ hit
  next q accepted =>
    by_cases eq : j = key
    · subst j
      simp [Ordinary.put] at hit;subst p
      exact populated_validate (full key) ok accepted
    simp [Ordinary.put,eq] at hit
    exact full _ _ hit

theorem Change.delete (live : h.objects o = some c) (key : Key) :
    Change h (h.set o {c with base := (c.base.delete key).2}) := by
  apply Change.update live (preserves_delete ..)
  intro full j p hit
  unfold Ordinary.delete at hit
  split at hit
  · exact full _ _ hit
  split at hit
  · simp [Ordinary.remove] at hit
    exact full _ _ hit.2
  exact full _ _ hit

theorem Change.of_effects (eff : Effects P h f) : Change h f := by
  induction eff with
  | grow ext => exact .grow ext
  | define _ live k d ok =>
    apply Change.define live
    cases d with
    | mk fields a b =>
      cases fields <;> simp only [descriptorInput,admissible] at *
      rw [ok.1,ok.2]
      exact ⟨callable_none _,callable_none _⟩
  | delete _ live k => exact .delete live k
  | prevent _ live => exact .update live (preserves_prevent _) id
  | prototype _ live p ext _ => exact .update live (preserves_proto _ _ (.inl ext)) id
  | thenDo _ _ left right => exact left.trans right

end Ecma262.Runtime.InvariantAudit.Inherited

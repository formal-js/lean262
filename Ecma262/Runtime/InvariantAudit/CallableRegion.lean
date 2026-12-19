module

public import Ecma262.Runtime.InvariantAudit.CallableTable

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap}
  {o : ObjectId} {c : Cell} {b : Ordinary}

/-- A prototype-closed selection of live objects. Data values need not
belong to the selection. Property access cannot call a getter or setter.
The functions themselves remain callable and may be constructors. -/
def Zone (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (h : Heap) :=
  ∀ i, P i → ∃ u, h.objects i = some u ∧ Kind opts u ∧ Clean u.base ∧ Route P u.base.prototype

theorem Zone.atObject (z : Zone opts P h) (mem : P o) (live : h.objects o = some c) :
    Kind opts c ∧ Clean c.base ∧ Route P c.base.prototype := by
  obtain ⟨_,f,rest⟩ := z o mem
  rw [live] at f; cases f; exact rest

/-- Unrestricted allocations, stack and environment changes. This is
strictly about retention of existing cells, with no semantic conditions
on observations or the historical ledger. -/
def Extends (h f : Heap) : Prop := ∀ i u, h.objects i = some u → f.objects i = some u

theorem Extends.refl (h : Heap) : Extends h h := fun _ _ eq => eq

theorem Extends.trans (a : Extends h f) (b : Extends f g) : Extends h g :=
  fun i u live => b i u (a i u live)

theorem Extends.alloc (noneYet : h.objects o = none) (c : Cell) : Extends h (h.set o c) := by
  intro i u live
  have ne : i ≠ o := by rintro rfl; rw [noneYet] at live; contradiction
  simp [Heap.set,ne,live]

theorem Kind.update (kind : Kind opts c) (b : Ordinary) : Kind opts {c with base := b} := by
  cases kind with
  | plain p => exact .plain ⟨p.flavor,p.array,p.noCall,p.noConstruct⟩
  | function a b r => exact .function a b r

/-- The actual movement preserves function identity, callability, code,
home realm and constructor bits even when the ordinary storage changes. -/
structure Move (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (h f : Heap) : Prop where
  next : Zone opts P f
  existing : ∀ i u, h.objects i = some u →
    ∃ b, f.objects i = some {u with base := b} ∧ Preserves u.base b

theorem Move.grow (z : Zone opts P h) (grow : Extends h f) : Move opts P h f := by
  constructor
  · intro i mem
    obtain ⟨u,live,ok⟩ := z i mem
    exact ⟨u,grow i u live,ok⟩
  · exact fun i u live => ⟨u.base,grow i u live,.refl _⟩

theorem Move.refl (z : Zone opts P h) : Move opts P h h := .grow z (.refl _)

theorem Move.transition (move : Move opts P h f) : ordinaryTransition h f := by
  intro i u live _
  obtain ⟨b,e,p⟩ := move.existing _ _ live
  exact ⟨_,e,rfl,p⟩

theorem Move.trans (a : Move opts P h f) (b : Move opts P f g) : Move opts P h g := by
  refine ⟨b.next,?_⟩
  intro i u live
  obtain ⟨base,fwd,p⟩ := a.existing _ _ live
  obtain ⟨final,last,q⟩ := b.existing _ _ fwd
  exact ⟨_,last,p.trans q⟩

theorem Move.change (z : Zone opts P h) (mem : P o) (live : h.objects o = some c)
    (clean : Clean b) (link : Route P b.prototype) (preserve : Preserves c.base b) :
    Move opts P h (h.set o {c with base := b}) := by
  have next : Kind opts {c with base := b} := (z.atObject mem live).1.update b
  constructor
  · intro j inside
    by_cases same : j = o
    · subst j; exact ⟨_,by simp [Heap.set],next,clean,link⟩
    obtain ⟨u,found,ok⟩ := z j inside
    exact ⟨_,by simp [Heap.set,same,found],ok⟩
  intro j u found
  by_cases same : j = o
  · subst j;rw [live] at found;cases found;exact ⟨b,by simp [Heap.set],preserve⟩
  exact ⟨u.base,by simp [Heap.set,same,found],.refl _⟩

/-- A compositional restriction on running arbitrary function code.
Allocation-only bodies satisfy it immediately. It also admits any finite
number of verified ordinary storage operations, including reentry. -/
inductive Effects (P : ObjectId → Prop) : Heap → Heap → Prop where
  | grow {h f : Heap} (fresh : Extends h f) : Effects P h f
  | define {h : Heap} {o : ObjectId} {c : Cell} (mem : P o) (live : h.objects o = some c) (k : Key) (d : Descriptor)
      (safe : admissible d) :
      Effects P h (h.set o {c with base := (c.base.defineOwnProperty k d).2})
  | delete {h : Heap} {o : ObjectId} {c : Cell} (mem : P o) (live : h.objects o = some c) (k : Key) :
      Effects P h (h.set o {c with base := (c.base.delete k).2})
  | prevent {h : Heap} {o : ObjectId} {c : Cell} (mem : P o) (live : h.objects o = some c) :
      Effects P h (h.set o {c with base := c.base.preventExtensions})
  | prototype {h : Heap} {o : ObjectId} {c : Cell} (mem : P o) (live : h.objects o = some c) (p : Option ObjectId)
      (ext : c.base.extensible = true) (route : Route P p) :
      Effects P h (h.set o {c with base := {c.base with prototype := p}})
  | thenDo {h f g : Heap} (first : Effects P h f) (last : Effects P f g) : Effects P h g

theorem Effects.move (effects : Effects P h f) (z : Zone opts P h) : Move opts P h f := by
  induction effects with
  | grow grew => exact .grow z grew
  | define mem live k d safe =>
    obtain ⟨_,ok,route⟩ := z.atObject mem live
    refine .change z mem live (clean_define ok safe k) ?_ (preserves_define ..)
    unfold Ordinary.defineOwnProperty;split <;> exact route
  | delete mem live k =>
    obtain ⟨_,ok,route⟩ := z.atObject mem live
    refine .change z mem live (clean_delete ok k) ?_ (preserves_delete ..)
    unfold Ordinary.delete;split <;> first | exact route | split <;> exact route
  | prevent mem live =>
    obtain ⟨_,ok,route⟩ := z.atObject mem live
    exact .change z mem live ok route (preserves_prevent _)
  | prototype mem live p ext route =>
    exact .change z mem live (z.atObject mem live).2.1 route (preserves_proto _ _ (.inl ext))
  | thenDo _ _ a b => exact (a z).trans (b (a z).next)

end Ecma262.Runtime.InvariantAudit.Callable

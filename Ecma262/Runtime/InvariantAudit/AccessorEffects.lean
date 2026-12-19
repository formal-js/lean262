module

public import Ecma262.Runtime.InvariantAudit.Histories

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Finite object-store effects admitted of callbacks. Existing objects
may be edited, including the receiver and the object hosting the accessor.
Allocations and effects outside the object store are unrestricted. -/
inductive Edit (h : Heap) (a : Ordinary) : Ordinary → Prop
  | define (k : Key) (d : Descriptor) (typed : descriptorInput h d) :
      Edit h a (a.defineOwnProperty k d).2
  | delete (k : Key) : Edit h a (a.delete k).2
  | prevent : Edit h a a.preventExtensions
  | prototype (p : Option ObjectId) (extensible : a.extensible = true) :
      Edit h a {a with prototype := p}

inductive Effects : Heap → Heap → Prop
  | extend (keep : ∀ o c, h.objects o = some c → f.objects o = some c) : Effects h f
  | edit (live : h.objects o = some c) (step : Edit h c.base b) :
      Effects h (h.set o {c with base := b})
  | trans (first : Effects h mid) (last : Effects mid f) : Effects h f

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

def Complete (h : Heap) (a : Ordinary) :=
  ∀ k p, a.own k = some p → populated h p

/-- A region consists of live ordinary noncallables. Its accessor
functions need not be ordinary and can belong to another realm. -/
def Live (P : ObjectId → Prop) (h : Heap) :=
  ∀ o, P o → ∃ c, h.objects o = some c ∧ Plain c ∧ Complete h c.base

theorem Live.atCell (ok : Live P h) (mem : P o) (live : h.objects o = some c) :
    Plain c ∧ Complete h c.base := by
  obtain ⟨u,found,info⟩ := ok _ mem
  cases Option.some.inj (found.symm.trans live)
  exact info

theorem Edit.base (step : Edit h a b) : Preserves a b := by
  cases step with
  | define => exact preserves_define _ _ _
  | delete => exact preserves_delete _ _
  | prevent => exact preserves_prevent _
  | prototype _ yes => exact preserves_proto _ _ (.inl yes)

theorem Edit.complete (step : Edit h a b) (ok : Complete h a) : Complete h b := by
  intro j p own
  cases step with
  | prevent | prototype => exact ok _ _ own
  | delete =>
    unfold Ordinary.delete at own
    split at own
    · exact ok _ _ own
    split at own
    · simp only [Ordinary.remove] at own
      split at own <;> first | contradiction | exact ok _ _ own
    exact ok _ _ own
  | define k desc typed =>
    unfold Ordinary.defineOwnProperty at own
    split at own
    · exact ok _ _ own
    next q valid =>
      by_cases same : j = k
      · subst j
        simp [Ordinary.put] at own
        subst p
        exact populated_validate (ok _) typed valid
      simp [Ordinary.put,same] at own
      exact ok _ _ own

theorem Effects.refl (h : Heap) : Effects h h := .extend (fun _ _ x => x)

theorem Effects.alloc (free : h.objects o = none) (u : Cell) : Effects h (h.set o u) := by
  apply Effects.extend
  intro j x present
  have ne : j ≠ o := by rintro rfl; rw [free] at present; contradiction
  simp [Heap.set,ne,present]

/-- Derive preservation of descriptors, callable identity and ordinary
families from the individual legal edits. -/
theorem Effects.objects (moves : Effects h f) (live : h.objects o = some c) :
    ∃ u, f.objects o = some u ∧ u.callable = c.callable ∧
      family u = family c ∧ Preserves c.base u.base ∧ (Plain c → Plain u) := by
  induction moves generalizing c with
  | extend keep => exact ⟨_,keep _ _ live,rfl,rfl,.refl _,id⟩
  | @edit x h b j found step =>
    by_cases eq : o = j
    · subst j
      cases Option.some.inj (found.symm.trans live)
      exact ⟨{x with base := b},by simp [Heap.set],rfl,rfl,step.base,fun p =>
        ⟨p.flavor,p.array,p.noCall,p.noConstruct⟩⟩
    exact ⟨c,by simp [Heap.set,eq,live],rfl,rfl,.refl _,id⟩
  | trans _ _ ih last =>
    obtain ⟨u,p,q,r,s,t⟩ := ih live
    obtain ⟨v,a,b,d,e,g⟩ := last p
    exact ⟨v,a,b.trans q,d.trans r,s.trans e,g ∘ t⟩

theorem Effects.forward (moves : Effects h f) : ordinaryTransition h f := by
  intro i u found _
  obtain ⟨_,q,_,s,t,_⟩ := moves.objects found
  exact ⟨_,q,s,t⟩


theorem Effects.calls (moves : Effects h f) (ok : callable h g) : callable f g := by
  intro i eq
  obtain ⟨x,live,yes⟩ := ok i eq
  obtain ⟨y,now,still,_⟩ := moves.objects live
  exact ⟨y,now,still.trans yes⟩

theorem Effects.complete (moves : Effects h f) (ok : Complete h a) : Complete f a := by
  intro j u live
  have p := ok j u live
  unfold populated at p ⊢
  cases eq : u.fields with
  | data => trivial
  | accessor =>
    rw [eq] at p
    exact ⟨moves.calls p.1,moves.calls p.2⟩

theorem Effects.live (moves : Effects h f) (ok : Live P h) : Live P f := by
  induction moves with
  | extend keep =>
    intro j mem
    obtain ⟨x,found,plain,complete⟩ := ok j mem
    exact ⟨x,keep _ _ found,plain,(Effects.extend keep).complete complete⟩
  | @edit x h b j found step =>
    intro i mem
    have lift := Effects.edit found step
    obtain ⟨u,here,plain,complete⟩ := ok i mem
    by_cases eq : i = j
    · subst i
      cases Option.some.inj (here.symm.trans found)
      exact ⟨{x with base := b},by simp [Heap.set],
        ⟨plain.flavor,plain.array,plain.noCall,plain.noConstruct⟩,
        lift.complete (step.complete complete)⟩
    exact ⟨u,by simp [Heap.set,eq,here],plain,lift.complete complete⟩
  | trans _ _ first last => exact last (first ok)

theorem Effects.carry (moves : Effects h f) (ledger : Tracked P seen h) :
    Tracked P seen f := by
  intro i
  rcases ledger i with init|⟨mem,u,live,record⟩
  · exact .inl init
  obtain ⟨x,now,_,_,pres,_⟩ := moves.objects live
  exact .inr ⟨mem,x,now,record.move pres⟩

theorem Effects.learn {m : Method α} {x : α} (moves : Effects h f) (mem : P o)
    (live : h.objects o = some c) (ledger : Tracked P seen h) (ans : Answer h f o c m x) :
    Tracked P (advance seen (normal o m x)) f := by
  intro i
  by_cases eq : i = o
  · subst i
    obtain ⟨u,now,_,_,pres,_⟩ := moves.objects live
    refine .inr ⟨mem,u,now,?_⟩
    simp only [normal,advance,↓reduceIte]
    exact (ledger.live live).learn ans live now pres
  rw [normal,skip_other _ _ _ eq]
  exact moves.carry ledger i

end Ecma262.Runtime.InvariantAudit.Accessors

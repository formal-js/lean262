module

public import Ecma262.Runtime.ArrayIteration.Products
public import Ecma262.Runtime.ObjectLists.Walk

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ArgumentAudit DestructuringAudit DestructuringAudit.Fresh
open StandardConstructors.Array (fill fill_cons)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 280000

/-- The index is a mathematical integer. Keep every allowed decimal
representation of 𝔽(i), also when successive integers round to the same
Number. The array length saturates independently of this counter. -/
def Placed (o : ObjectId) (h : Heap) (c : Cell) (i : Nat) : List Value → Heap → Prop
  | [], f => f = h
  | v :: vs, f =>
    ∃ s, Number.ToString (Number.ofInt i) decimal s ∧
      let d := install c (lengthAfter i) i (.str s) v
      Placed o (h.set o d) d (i+1) vs f

def array (r : Realm) (items : List Value) : Effect ObjectId := fun h f out =>
  ∃ o, h.objects o = none ∧ out = .ok o ∧ Placed o (h.set o (ArrayInstances.initial r 0))
    (ArrayInstances.initial r 0) 0 items f

variable {δ : Dispatch} {r : Realm} {h f : Heap} {o : ObjectId} {c : Cell}
    {vs : List Value} {i : Nat} {out : Outcome ObjectId}

theorem Placed.ready (p : Placed o h c i vs f)
    (found : h.objects o = some c) (ready : Ready c (lengthAfter i)) :
    ∃ d, f.objects o = some d ∧ Ready d (lengthAfter (i+vs.length)) ∧
      d.base.prototype = c.base.prototype := by
  induction vs generalizing h c i with
  | nil => rw [Placed] at p; subst f; exact ⟨_,found,ready,rfl⟩
  | cons v tail ih =>
    rw [Placed] at p
    obtain ⟨s,fmt,p⟩ := p
    have piece := ready.install fmt v
    have step := piece.ready
    rw [next_length] at step
    obtain ⟨d,seen,done,proto⟩ := ih p (Heap.get_set ..) step
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm]
    exact ⟨_,seen,done,proto.trans piece.proto⟩

private theorem place (arrays : TemplateAudit.Arrays δ)
    (found : h.objects o = some c) (ready : Ready c (lengthAfter i)) :
    run δ (fill o i vs) h f out ↔ out = .ok o ∧ Placed o h c i vs f := by
  induction vs generalizing h c i with
  | nil =>
    rw [Placed]
    change Runs _ _ (.done o) _ _ ↔ _
    constructor
    · intro p; cases p; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,p⟩; cases p; exact .done
  | cons v vs ih =>
    have split : run δ (fill o i (v::vs)) =
        followed (appendValue δ o i v) (fun _ => run δ (fill o (i+1) vs)) := by
      simp only [fill_cons,appendValue,run_bind,run_define,followed_assoc]
    rw [split,Placed]
    constructor
    · rintro (⟨_,_,first,more⟩|⟨_,failed,_⟩)
      · obtain ⟨_,text,rfl,_⟩ := (append_iff arrays found ready i v).mp first
        have step := (ready.install text v).ready
        rw [next_length] at step
        obtain ⟨eq,rest⟩ := (ih (Heap.get_set ..) step).mp more
        exact ⟨eq,_,text,rest⟩
      · obtain ⟨_,_,_,bad⟩ := (append_iff arrays found ready i v).mp failed
        cases bad
    · rintro ⟨eq,_,text,more⟩
      ·
        have step := (ready.install text v).ready
        rw [next_length] at step
        exact .inl ⟨_,(),(append_iff arrays found ready i v).mpr ⟨_,text,rfl,rfl⟩,
          (ih (Heap.get_set ..) step).mpr ⟨eq,more⟩⟩

theorem run_array (arrays : TemplateAudit.Arrays δ) (r : Realm) (vs : List Value) :
    run δ (createArrayFromList r vs) = array r vs := by
  change run δ (Program.bind (alloc (ArrayInstances.initial r 0)) (fun o => fill o 0 vs)) = _
  rw [run_bind,run_alloc]
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,_,⟨o,empty,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,empty,(place arrays (Heap.get_set ..) (i := 0) (ready_new _)).mp more⟩
  · rintro ⟨o,empty,placed⟩
    exact .inl ⟨_,_,⟨o,empty,rfl,rfl⟩,(place arrays (Heap.get_set ..) (i := 0) (ready_new _)).mpr placed⟩

theorem length (made : array r vs h f (.ok o)) :
    h.objects o = none ∧ ∃ d, f.objects o = some d ∧
      Ready d (lengthAfter vs.length) ∧ d.base.prototype = some r.arrayProto := by
  obtain ⟨_,clear,eq,p⟩ := made
  cases eq
  have ok := p.ready (Heap.get_set ..) (ready_new _)
  rw [Nat.zero_add] at ok
  exact ⟨clear,ok⟩

end Ecma262.Runtime.ObjectLists

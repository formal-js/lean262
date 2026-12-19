module

public import Ecma262.Runtime.ArrayLiteralAudit.Boundaries
public import Ecma262.Runtime.DestructuringAudit.Fresh.History
public import Ecma262.Runtime.DestructuringAudit.Array

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
open ReferenceRecords ArgumentAudit LiteralObjects DestructuringAudit.Fresh
open TemplateAudit (Arrays)

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h final start before : Heap} {c : Cell}
    {it : IteratorRecord} {pos initial : Position} {i : Nat} {writes : Log}

private theorem traced (arrays : Arrays δ) (frame : Unchanged δ r o start initial)
    (prior : Prefix δ r o start initial (it,i) h) (op : it.done = false)
    (live : h.objects o = some c) (ready : Ready c (lengthAfter i))
    (proof : Spread δ r o it i h final out) :
    ∃ log reply, History δ r o (it,i) h final (.ok (it.finish,reply)) log ∧
      out = reply.map (fun _ => i + log.length) := by
  induction proof generalizing c with
  | done last => exact ⟨[],.ok (),.endOfInput op last,rfl⟩
  | abrupt bad => exact ⟨[],.error _,.failed op bad,rfl⟩
  | failedDefinition item failed =>
    have found := (frame prior op item).trans live
    obtain ⟨_,_,_,bad⟩ := (append_iff arrays found ready _ _).mp failed
    cases bad
  | @more _ _ v index _ _ _ item wrote _ ih =>
    have found := (frame prior op item).trans live
    obtain ⟨s,fmt,rfl,_⟩ := (append_iff arrays found ready _ _).mp wrote
    have after := (ready.install fmt v).ready
    rw [next_length] at after
    obtain ⟨log,reply,history,eq⟩ := ih (prior.advance op item wrote) (Heap.get_set ..) after
    refine ⟨_,reply,.more op item found ready (.choice fmt) history,?_⟩
    rw [List.length_cons,show index + (log.length + 1) = index+1+log.length by omega]
    exact eq

private theorem replay (arrays : Arrays δ)
    (history : History δ r o pos h final result writes) (op : pos.1.done = false) :
    ∃ reply, result = .ok (pos.1.finish,reply) ∧
      Spread δ r o pos.1 pos.2 h final (reply.map fun _ => pos.2 + writes.length) := by
  induction history with
  | finished done => exact False.elim (by simp [done] at op)
  | endOfInput _ last => exact ⟨.ok (),rfl,.done last⟩
  | failed _ bad => exact ⟨.error _,rfl,.abrupt bad⟩
  | @more _ _ _ v _ index _ _ _ log _ next live ready format _ ih =>
    obtain ⟨reply,eq,tail⟩ := ih op
    cases format with | choice fmt =>
      refine ⟨_,eq,?_⟩
      simp only [List.length_cons,show index + (log.length + 1) = index+1+log.length by omega]
      exact .more next ((append_iff arrays live ready _ v).mpr ⟨_,fmt,rfl,rfl⟩) tail

/-- On a fresh array, GetIterator gives a new open iterator. Under a
frame hypothesis just for the steps reached in this run, every spread
is exactly a history of successful definitions followed by end-of-input
or an abrupt step. The history gives the rendered property keys and the
observable prefix remaining in the heap, even when iteration fails. -/
theorem spread_iff (arrays : Arrays δ) (got : sync δ r source before h (.ok it))
    (frame : Unchanged δ r o h (it,i)) (live : h.objects o = some c)
    (ready : Ready c (lengthAfter i)) :
    Spread δ r o it i h final out ↔
      ∃ log reply b, History δ r o (it,i) h final (.ok (it.finish,reply)) log ∧
        out = reply.map (fun _ => i + log.length) ∧
        final.objects o = some b ∧ Contents c b i log := by
  have op := DestructuringAudit.sync_open _ got
  constructor
  · intro steps
    obtain ⟨log,reply,history,eq⟩ := traced arrays frame .startAt op live ready steps
    obtain ⟨b,found,fields⟩ := history.contents arrays frame .startAt live ready
    exact ⟨_,_,b,history,eq,found,fields⟩
  · rintro ⟨log,reply,_,history,rfl,_⟩
    obtain ⟨answer,eq,steps⟩ := replay arrays history op
    cases eq
    exact steps

/-- A property written at or beyond the length limit succeeds, leaves
length unchanged, and may overwrite a previously rounded key. -/
theorem above_limit (arrays : Arrays δ) (live : h.objects o = some c)
    (ready : Ready c (2^32-1)) (large : 2^32-1 ≤ i) (v : Value) :
    ∃ final b s, Runs δ h (addElement o i v) final (.ok (i+1)) ∧
      Number.ToString (Number.ofInt i) decimal s ∧ Ordinary.arrayIndex (.str s) = none ∧
      final.objects o = some b ∧ Ready b (2^32-1) ∧ b.base.own (.str s) = some (data v) ∧
      ∀ k, k ≠ .str s → b.base.own k = c.base.own k := by
  have sat : lengthAfter i = 2^32-1 := Nat.min_eq_right large
  have start : Ready c (lengthAfter i) := sat.symm ▸ ready
  obtain ⟨s,format⟩ := Number.ToString.total (Number.ofInt i) decimal
  refine ⟨_,_,s,(store_iff arrays live start v).mpr ⟨s,format,rfl,rfl⟩,format,
    (classification format).trans (ite_eq_right (Nat.not_lt.mpr large)),Heap.get_set ..,?_⟩
  rw [sat]
  exact overwrite ready large format v

end Ecma262.Runtime.ArrayLiteralAudit

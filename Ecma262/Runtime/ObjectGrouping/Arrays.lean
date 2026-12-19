module

public import Ecma262.Runtime.StandardConstructors.Entries
public import Ecma262.Runtime.ObjectGrouping.Order

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open TemplateAudit (Arrays Exact)
open DestructuringAudit.Fresh (Ready lengthAfter data)
open StandardConstructors.Array (fill fill_cons)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {h final : Heap} {r : Realm} {c : Cell} {vs : List Value}
    {o : ObjectId} {i : Nat} {k : Key}

/-- Decimal property names in the full safe-integer range. Canonical
spellings in this range are independent of the decimal choice. -/
def Position (k : Key) (i : Nat) := Index.Spelling k i ∧ i < 2^53

theorem Position.integer (p : Position k i) :
    Index.IntegerIndex (fun _ _ => false) k i := (Index.integer_iff _ _ _).mpr p

theorem Position.render (p : Position k i) (δ : Dispatch) (h : Heap) :
    Exact δ h (indexKey i) h k := by
  intro last out
  rw [Index.index_key_iff (fun _ _ => false) _ _ _ _ p.2]
  refine and_congr_right fun _ => ⟨?_,fun eq => ⟨_,eq,p.integer⟩⟩
  rintro ⟨_,rfl,idx⟩
  rw [Index.integer_unique_key idx p.integer]

theorem Position.not_length (p : Position k i) (δ : Dispatch) (h : Heap) : k ≠ lengthKey := by
  obtain ⟨_,_,format,eq⟩ := (DestructuringAudit.Fresh.index_run _ _ _ _).mp (p.render δ h).run
  cases eq
  exact DestructuringAudit.Fresh.not_length format

/-- Beyond 2^32−2, indexed decimal names are ordinary data properties:
all the group items remain present but array length no longer grows. -/
structure ArrayData (r : Realm) (vs : List Value) (c : Cell) : Prop where
  ready : Ready c (lengthAfter vs.length)
  parent : c.base.prototype = some r.arrayProto
  entries : ∀ k i, Position k i → c.base.own k = vs[i]?.map data
  other : ∀ k, k ≠ lengthKey → (∀ i, ¬Position k i) → c.base.own k = none

theorem ArrayData.empty (δ : Dispatch) (h : Heap) (r : Realm) :
    ArrayData r [] (ArrayInstances.initial r 0) := by
  obtain ⟨_,parent,_,_,_,absent⟩ := ArrayInstances.initial_properties r none (n := 0) (by decide)
  refine ⟨DestructuringAudit.Fresh.ready_new r,parent,?_,fun k ne _ => absent k ne⟩
  intro k i idx
  simpa using absent k (idx.not_length δ h)

theorem ArrayData.snoc {s : JSString} (a : ArrayData r vs c)
    (idx : Position (.str s) vs.length)
    (format : Number.ToString (Number.ofInt vs.length) decimal s)
    (v : Value) (δ : Dispatch) (h : Heap) :
    ArrayData r (vs ++ [v]) (DestructuringAudit.Fresh.install c (lengthAfter vs.length)
      vs.length (.str s) v) := by
  have change := a.ready.install format v
  refine ⟨?_,change.proto.trans a.parent,?_,?_⟩
  · rw [List.length_append,List.length_singleton,← DestructuringAudit.Fresh.next_length]
    exact change.ready
  · intro key i pos
    by_cases same : i = vs.length
    · subst i
      cases Index.integer_unique_key pos.integer idx.integer
      simpa using change.written
    have ne : key ≠ .str s := by
      rintro rfl; exact same (Index.integer_unique_value pos.integer idx.integer)
    rw [change.kept _ ne (pos.not_length δ h),a.entries _ _ pos]
    by_cases small : i < vs.length
    · rw [List.getElem?_append_left small]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp;omega)]
  · intro key notLength notPos
    have ne : key ≠ .str s := by rintro rfl; exact notPos _ idx
    rw [change.kept _ ne notLength,a.other _ notLength notPos]

theorem fill_exact (arrays : Arrays δ) (live : h.objects o = some c)
    (a : ArrayData r vs c) (rest : List Value) (bound : vs.length + rest.length < 2^53) :
    ∃ last cell, Exact δ h (fill o vs.length rest) last o ∧ last.objects o = some cell ∧
      ArrayData r (vs ++ rest) cell ∧ ∀ j, j ≠ o → last.objects j = h.objects j := by
  induction rest generalizing h vs c with
  | nil =>
    rw [List.append_nil]
    exact ⟨_,_,Exact.done _ _ _,live,a,fun _ _ => rfl⟩
  | cons v rest ih =>
    obtain ⟨key,idx⟩ := Index.for_every_integer (fun _ _ => false) vs.length (by omega)
    have pos : Position key vs.length := (Index.integer_iff _ _ _).mp idx
    have render := pos.render δ h
    obtain ⟨_,s,format,eq⟩ := (DestructuringAudit.Fresh.index_run _ _ _ _).mp render.run
    cases eq
    have define := a.ready.definition arrays live format v
    have next := a.snoc pos format v δ h
    obtain ⟨last,cell,done,found,correct,other⟩ :=
      ih (Heap.get_set h o _) next (by simp at bound ⊢;omega)
    rw [List.length_append,List.length_singleton] at done
    rw [List.append_assoc,List.singleton_append] at correct
    rw [fill_cons]
    exact ⟨_,_,render.bind (define.bind done),found,correct,
      fun j ne => (other _ ne).trans (Heap.get_other _ _ _ _ ne)⟩

theorem array_iff (arrays : Arrays δ) (bound : vs.length < 2^53) :
    Runs δ h (createArrayFromList r vs) final out ↔
      ∃ o, h.objects o = none ∧ out = .ok o ∧
        Exact δ (h.set o (ArrayInstances.initial r 0)) (fill o 0 vs) final o ∧
        (∃ c, final.objects o = some c ∧ ArrayData r vs c) ∧
        ∀ j, j ≠ o → final.objects j = h.objects j := by
  change Runs δ h (Program.bind (arrayCreate r 0) (fun o => fill o 0 vs)) _ _ ↔ _
  rw [Conventions.steps_iff]
  simp only [ArrayInstances.create_iff,show (0:Nat) < 2^32 by decide,ite_true]
  constructor
  · rintro ⟨_,_,⟨o,fresh,rfl,rfl⟩,tail⟩
    obtain ⟨_,_,ex,found,correct,other⟩ := fill_exact arrays (Heap.get_set h o _)
      (ArrayData.empty δ h r) vs (by simpa)
    obtain ⟨rfl,rfl⟩ := (ex _ _).mp tail
    exact ⟨o,fresh,rfl,ex,⟨_,found,correct⟩,
      fun j ne => (other _ ne).trans (Heap.get_other _ _ _ _ ne)⟩
  · rintro ⟨o,fresh,rfl,ex,_⟩
    exact ⟨_,_,⟨o,fresh,rfl,rfl⟩,ex.run⟩

end Ecma262.Runtime.ObjectGrouping

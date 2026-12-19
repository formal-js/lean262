module

public import Ecma262.Runtime.MemoryStability.Swap

@[expose] public section

namespace Ecma262.Runtime.MemoryStability.Adjacent

open Memory

variable {E : Type} {x : Execution E} {a b u v : E} {mo mo' : Rel E}

/-- Removing an occurrence from a total order and inserting it at
a cut. This does not require the order or either side of the cut to
be finite or well-founded. -/
def insertAt (mo : Rel E) (e : E) (left : E → Prop) : Rel E := fun u v =>
  (u = e ∧ v ≠ e ∧ ¬ left v) ∨ (u ≠ e ∧ v = e ∧ left u) ∨ (u ≠ e ∧ v ≠ e ∧ mo u v)

theorem total_insert (total : StrictTotal mo) (e : E) (left : E → Prop)
    (down : ∀ i j, mo i j → left j → left i) : StrictTotal (insertAt mo e left) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro i (⟨rfl,ne,_⟩|⟨ne,rfl,_⟩|⟨_,_,bad⟩)
    · contradiction
    · contradiction
    · exact total.1.1 i bad
  · intro i j k ij jk
    rcases ij with ⟨rfl,_,right⟩|⟨ni,rfl,h⟩|⟨ni,nj,ij⟩ <;>
      rcases jk with ⟨eq,nk,r⟩|⟨_,eq,q⟩|⟨_,nk,jk⟩ <;> try contradiction
    · exact .inl ⟨rfl,nk,fun hk => right (down j k jk hk)⟩
    · have ne : i ≠ k := fun eq => r (eq ▸ h)
      exact .inr (.inr ⟨ni,nk,(total.2 i k ne).resolve_right (fun ki => r (down k i ki h))⟩)
    · exact .inr (.inl ⟨ni,eq,down i j ij q⟩)
    · exact .inr (.inr ⟨ni,nk,total.1.2 i j k ij jk⟩)
  · intro i j ne
    by_cases first : i = e
    · have last : j ≠ e := fun h => ne (first.trans h.symm)
      by_cases h : left j
      · exact .inr (.inr (.inl ⟨last,first,h⟩))
      · exact .inl (.inl ⟨first,last,h⟩)
    by_cases last : j = e
    · by_cases h : left i
      · exact .inl (.inr (.inl ⟨first,last,h⟩))
      · exact .inr (.inl ⟨last,first,h⟩)
    exact (total.2 i j ne).imp (fun h => .inr (.inr ⟨first,last,h⟩))
      (fun h => .inr (.inr ⟨last,first,h⟩))

variable [DecidableEq E]

/-- The new total order respects all new direct edges. Any pair
added by moving a read earlier or a write later has a particular
unordered event as the corresponding endpoint. -/
structure Extension (p : Adjacent x a b) (mo mo' : Rel E) : Prop where
  total : StrictTotal mo'
  direct : ∀ i j, p.result.edge i j → mo' i j
  moved : ∀ i j, mo' i j → mo i j ∨
    (i = b ∧ read (x.event b)) ∨ (j = a ∧ write (x.event a))

variable (p : Adjacent x a b)

theorem extension (ok : x.Valid) (order : x.memoryOrder mo) : ∃ mo', p.Extension mo mo' := by
  have ab := order.2.1 _ _ p.old
  have trans := order.1.1.2
  have irrefl := order.1.1.1
  rcases p.kind with ⟨_,r⟩|⟨w,_,_⟩
  · refine ⟨insertAt mo b (fun i => mo i a),total_insert order.1 _ _
      (fun i j ij ja => trans i j a ij ja),?_,?_⟩
    · intro i j edge
      by_cases first : i = b
      · subst i
        rcases p.edge edge with h|⟨_,rfl⟩
        · have bj := order.2.1 b j h
          exact .inl ⟨rfl,fun eq => irrefl b (eq ▸ bj),
            fun ja => irrefl b (trans _ _ _ bj (trans _ _ _ ja ab))⟩
        · exact .inl ⟨rfl,p.ne.symm,irrefl _⟩
      have before := (p.edge edge).resolve_right (fun bad => first bad.1)
      right
      by_cases last : j = b
      · subst j
        have ne : i ≠ a := by rintro rfl; exact p.no_edge ok edge
        exact .inl ⟨first,rfl,order.2.1 _ _ (p.incoming ok before ne)⟩
      exact .inr ⟨first,last,order.2.1 _ _ before⟩
    · rintro i j (⟨eq,_,_⟩|⟨_,rfl,ia⟩|⟨_,_,ij⟩)
      · exact .inr (.inl ⟨eq,r⟩)
      · exact .inl (trans i _ _ ia ab)
      · exact .inl ij
  · refine ⟨insertAt mo a (fun i => ¬mo b i),total_insert order.1 _ _
      (fun i j ij no bi => no (trans b i j bi ij)),?_,?_⟩
    · intro i j edge
      by_cases last : j = a
      · subst j
        rcases p.edge edge with h|⟨rfl,_⟩
        · have ia := order.2.1 i a h
          exact .inr (.inl ⟨fun eq => irrefl a (eq ▸ ia),rfl,
            fun bi => irrefl a (trans _ _ _ ab (trans _ _ _ bi ia))⟩)
        · exact .inr (.inl ⟨p.ne,rfl,irrefl _⟩)
      have before := (p.edge edge).resolve_right (fun bad => last bad.2)
      by_cases first : i = a
      · subst i
        have ne : j ≠ b := by rintro rfl; exact p.no_edge ok edge
        exact .inl ⟨rfl,last,fun no => no (order.2.1 _ _ (p.outgoing ok before ne))⟩
      exact .inr (.inr ⟨first,last,order.2.1 _ _ before⟩)
    · rintro i j (⟨rfl,_,yes⟩|⟨_,eq,_⟩|⟨_,_,ij⟩)
      · exact .inl (trans i _ _ ab (Classical.byContradiction yes))
      · exact .inr (.inr ⟨eq,w⟩)
      · exact .inl ij

variable {p : Adjacent x a b}

theorem Extension.extendsHB (ext : p.Extension mo mo') (h : p.result.hb u v) : mo' u v := by
  induction h with
  | edge h => exact ext.direct _ _ h
  | trans _ _ l r => exact ext.total.1.2 _ _ _ l r

theorem Extension.acyclic (ext : p.Extension mo mo') (h : p.result.hb u v) : u ≠ v := by
  rintro rfl
  exact ext.total.1.1 u (ext.extendsHB h)

/-- The only possible *new* happens-before pair is the swapped pair.
In particular this includes paths through synchronization by other agents. -/
theorem Extension.recover (ext : p.Extension mo mo') (ok : x.Valid)
    (h : p.result.hb u v) : x.hb u v ∨ u = b ∧ v = a := by
  induction h with
  | edge h => exact p.edge h
  | @trans u m v l r ihl ihr =>
    have ne := ext.acyclic (Path.trans l r)
    left
    rcases ihl with h|⟨rfl,rfl⟩ <;> rcases ihr with k|⟨eq,rfl⟩
    · exact .trans h k
    · subst m; exact p.incoming ok h ne
    · exact p.outgoing ok k ne.symm
    · exact False.elim (p.ne eq.symm)

/-- Reads followed by writes and writes followed by reads are never
new happens-before pairs. -/
theorem Extension.read_write (ext : p.Extension mo mo') (ok : x.Valid)
    (r : (x.event u).reads) (w : (x.event v).writes)
    (h : p.result.hb u v) : x.hb u v := by
  rcases ext.recover ok h with h|⟨rfl,rfl⟩
  · exact h
  exact False.elim (p.kind.elim (fun rs => rs.1.only.2 w) (fun ws => ws.2.1.only.2 r))

theorem Extension.write_read (ext : p.Extension mo mo') (ok : x.Valid)
    (w : (x.event u).writes) (r : (x.event v).reads)
    (h : p.result.hb u v) : x.hb u v := by
  rcases ext.recover ok h with h|⟨rfl,rfl⟩
  · exact h
  exact False.elim (p.kind.elim (fun rs => rs.2.only.2 w) (fun ws => ws.1.only.2 r))

theorem Extension.write_write (ext : p.Extension mo mo') (ok : x.Valid)
    {s t : Region} {i : Nat} (w : (x.event u).writes)
    (us : (x.event u).region = some s) (vt : (x.event v).region = some t)
    (si : s.contains i) (ti : t.contains i) (h : p.result.hb u v) : x.hb u v := by
  rcases ext.recover ok h with h|⟨rfl,rfl⟩
  · exact h
  exact False.elim (p.kind.elim (fun rs => rs.2.only.2 w)
    (fun ws => ws.2.2 t s i vt us ti si))

theorem Extension.coherent (ext : p.Extension mo mo') (ok : x.Valid) :
    p.result.coherent := by
  intro i r j w read range hit
  obtain ⟨write,t,wt,ti⟩ := (ok.sourcesOk i r read range).2.2 j w hit
  obtain ⟨front,between⟩ := ok.coherence i r j w read range hit
  refine ⟨fun h => front (ext.read_write ok read write h),?_⟩
  rintro ⟨v,s,wv,vs,si,before,after⟩
  exact between ⟨v,s,wv,vs,si,ext.write_write ok write wt vs ti si before,
    ext.write_read ok wv read after⟩

end Ecma262.Runtime.MemoryStability.Adjacent

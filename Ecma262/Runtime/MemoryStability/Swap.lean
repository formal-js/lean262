module

public import Ecma262.Memory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MemoryStability

open Memory

variable {E : Type} {x : Execution E} {a b u v : E}

/-- Transpose two event occurrences in one agent's order. In particular
this operation preserves the read-from lists (by occurrence), all choices
and both kinds of externally supplied synchronization. -/
def flip [DecidableEq E] (a b e : E) := if e = a then b else if e = b then a else e

section
variable [DecidableEq E]

theorem flip_self (a b e : E) : flip a b (flip a b e) = e := by
  by_cases first : e = a
  · subst e; by_cases eq : b = a <;> simp [flip,eq]
  by_cases second : e = b
  · subst e; simp [flip,first]
  simp [flip,first,second]

theorem owner (own : x.agent a = x.agent b) (e : E) :
    x.agent (flip a b e) = x.agent e := by
  unfold flip; split
  · subst e; exact own.symm
  split
  · subst e; exact own
  rfl

def swap (x : Execution E) (a b : E) (own : x.agent a = x.agent b) : Execution E :=
  { x with
    index := fun e => x.index (flip a b e)
    unique := by
      intro u v agent index
      have eq := x.unique (flip a b u) (flip a b v)
        (by rw [owner own,owner own,agent]) index
      simpa only [flip_self] using congrArg (flip a b) eq
    initial := by
      intro e i lt
      obtain ⟨w,agent,index⟩ := x.initial _ i lt
      exact ⟨flip a b w,by rw [owner own,agent,owner own],by rw [flip_self]; exact index⟩ }

end

def ordinary (e : Event) := e.region.isSome = true ∧ ¬e.sc ∧ ¬e.init
def read (e : Event) := e.reads ∧ ¬e.sc
def write (e : Event) := e.writes ∧ ¬e.sc ∧ ¬e.init

theorem read.only {e : Event} (r : read e) : ordinary e ∧ ¬e.writes := by
  cases e <;> simp_all [read,ordinary,Event.reads,Event.region,Event.init,Event.writes,Event.sc]

theorem write.only {e : Event} (w : write e) : ordinary e ∧ ¬e.reads := by
  cases e <;> simp_all [write,ordinary,Event.reads,Event.region,Event.writes,Event.sc]

/-- Disjoint *integer indices*, as used by the draft's happens-before
consistency condition. Distinct block identities alone do not imply it. -/
def separate (e f : Event) :=
  ∀ r s i, e.region = some r → f.region = some s → r.contains i → ¬s.contains i

/-- Sufficient conditions for the swap of two unordered reads or two
disjoint unordered writes. Initializing writes with an overlapping range
can add edges from other agents. We require those predecessors already
to precede the first event. No adjacency in memory order is assumed. -/
structure Adjacent (x : Execution E) (a b : E) : Prop where
  own : x.agent a = x.agent b
  next : x.index b = x.index a + 1
  kind : (read (x.event a) ∧ read (x.event b)) ∨
    (write (x.event a) ∧ write (x.event b) ∧ separate (x.event a) (x.event b))
  initBefore : ∀ w, (x.event w).init → x.overlapping w b → x.hb w a

namespace Adjacent
variable (p : Adjacent x a b)
include p

theorem left : ordinary (x.event a) := p.kind.elim (·.1.only.1) (·.1.only.1)

theorem right : ordinary (x.event b) := p.kind.elim (·.2.only.1) (·.2.1.only.1)

theorem ne : b ≠ a := by
  have diff := p.next
  intro eq
  rw [eq] at diff
  omega

theorem old : x.hb a b := .edge (.inl ⟨p.own,by rw [p.next]; omega⟩)

omit p in
private theorem incoming_edge (ok : x.Valid) (ev : ordinary (x.event v))
    (edge : x.edge u v) : x.agentOrder u v ∨ ((x.event u).init ∧ x.overlapping u v) := by
  rcases edge with h|(h|h|h)|h
  · exact .inl h
  · exact False.elim (ev.2.1 h.2.1)
  · have bad := ev.1; rw [(x.syncTypes _ _ h).2] at bad; contradiction
  · exact False.elim ((ok.hostOk.2.1 _ _ h).2 ev.1)
  · exact .inr h

omit p in
private theorem outgoing_edge (ok : x.Valid) (ev : ordinary (x.event u))
    (edge : x.edge u v) : x.agentOrder u v := by
  rcases edge with h|(h|h|h)|h
  · exact h
  · exact False.elim (ev.2.1 h.2.2.1)
  · have bad := ev.1; rw [(x.syncTypes _ _ h).1] at bad; contradiction
  · exact False.elim ((ok.hostOk.2.1 _ _ h).1 ev.1)
  · exact False.elim (ev.2.2 h.1)

omit p in
private theorem last (path : x.hb u v) :
    x.edge u v ∨ ∃ w, x.hb u w ∧ x.edge w v := by
  induction path with
  | edge e => exact .inl e
  | trans l r _ ih =>
    rcases ih with h|⟨w,pr,e⟩
    · exact .inr ⟨_,l,h⟩
    · exact .inr ⟨w,.trans l pr,e⟩

omit p in
private theorem first (path : x.hb u v) :
    x.edge u v ∨ ∃ w, x.edge u w ∧ x.hb w v := by
  induction path with
  | edge e => exact .inl e
  | trans l r ih _ =>
    rcases ih with h|⟨w,e,pr⟩
    · exact .inr ⟨_,h,r⟩
    · exact .inr ⟨w,e,.trans pr r⟩

theorem incoming (ok : x.Valid) (old : x.hb u b) (diff : u ≠ a) : x.hb u a := by
  have step : ∀ w, x.edge w b → w ≠ a → x.hb w a := by
    intro w edge ne
    rcases incoming_edge ok p.right edge with ⟨same,lt⟩|⟨init,overlap⟩
    · have own := same.trans p.own.symm
      have no : x.index w ≠ x.index a := fun eq => ne (x.unique _ _ own eq)
      exact .edge (.inl ⟨own,by rw [p.next] at lt; omega⟩)
    · exact p.initBefore w init overlap
  rcases last old with edge|⟨w,h,edge⟩
  · exact step u edge diff
  by_cases eq : w = a
  · exact eq ▸ h
  exact .trans h (step w edge eq)

theorem outgoing (ok : x.Valid) (old : x.hb a v) (diff : v ≠ b) : x.hb b v := by
  have step : ∀ w, x.edge a w → w ≠ b → x.hb b w := by
    intro w edge ne
    obtain ⟨same,lt⟩ := outgoing_edge ok p.left edge
    have own := p.own.symm.trans same
    have no : x.index w ≠ x.index b := fun eq => ne (x.unique _ _ own.symm eq)
    exact .edge (.inl ⟨own,by have := p.next; omega⟩)
  rcases first old with edge|⟨w,edge,h⟩
  · exact step v edge diff
  by_cases eq : w = b
  · exact eq ▸ h
  exact .trans (step w edge eq) h

variable [DecidableEq E]
abbrev result (p : Adjacent x a b) := swap x a b p.own

theorem reversed : p.result.agentOrder b a :=
  ⟨p.own.symm, by change x.index (flip a b b) < x.index (flip a b a); simp [flip,p.ne,p.next]⟩

theorem order_edge (h : p.result.agentOrder u v) :
    x.agentOrder u v ∨ u = b ∧ v = a := by
  obtain ⟨own,lt⟩ := h
  change x.agent u = x.agent v at own
  change x.index (flip a b u) < x.index (flip a b v) at lt
  have next := p.next
  by_cases ua : u = a
  · subst u
    by_cases va : v = a
    · subst v; omega
    by_cases vb : v = b
    · subst v; simp [flip,p.ne,p.next] at lt; omega
    · simp only [flip,↓reduceIte,va,vb] at lt
      exact .inl ⟨own,by omega⟩
  by_cases ub : u = b
  · subst u
    by_cases va : v = a
    · exact .inr ⟨rfl,va⟩
    by_cases vb : v = b
    · subst v; omega
    have neq : x.index b ≠ x.index v := fun eq => vb (x.unique _ _ own eq).symm
    simp only [flip,va,vb,p.ne,↓reduceIte] at lt
    exact .inl ⟨own,by omega⟩
  left
  refine ⟨own,?_⟩
  by_cases va : v = a
  · subst v
    have neq : x.index u ≠ x.index a := fun eq => ua (x.unique _ _ own eq)
    simp only [flip,ua,ub,↓reduceIte] at lt
    omega
  by_cases vb : v = b
  · subst v
    simp only [flip,ua,ub,p.ne,↓reduceIte] at lt
    omega
  simpa only [flip,↓reduceIte,ua,ub,va,vb] using lt

theorem edge (h : p.result.edge u v) : x.hb u v ∨ u = b ∧ v = a := by
  rcases h with ao|rest
  · exact (p.order_edge ao).imp_left fun h => .edge (.inl h)
  · exact .inl (.edge (.inr rest))

theorem no_edge (ok : x.Valid) : ¬p.result.edge a b := by
  rintro (ao|sync|init)
  · exact Nat.lt_asymm ao.2 p.reversed.2
  · rcases sync with h|h|h
    · exact p.left.2.1 h.2.2.1
    · have bad := p.left.1; rw [(x.syncTypes _ _ h).1] at bad; contradiction
    · exact (ok.hostOk.2.1 _ _ h).1 p.left.1
  · exact p.left.2.2 init.1

end Adjacent
end Ecma262.Runtime.MemoryStability

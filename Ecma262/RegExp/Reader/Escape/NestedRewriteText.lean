module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteParser

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- No original class or escape introducer. No restriction on nesting,
number or position of raw delimiters, or well-formedness of UTF-16. -/
def Direct (s : JSString) : Prop := ∀ u ∈ s.val, u.val ≠ 91 ∧ u.val ≠ 92

variable {s : JSString} {xs : Source}

theorem Direct.proposal (h : Direct s) : propose false s.val = s.val.flatMap emit := by
  unfold Direct at h
  generalize s.val = us at h ⊢
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨noClass,noEsc⟩ := h u (.head _)
    have tail := ih (fun v m => h v (.tail _ m))
    cases us with
    | nil => simp [propose,emit]
    | cons v vs =>
      rw [propose,ite_eq_right noEsc,ite_eq_right noClass,List.flatMap_cons,← tail]
      simp [emit]

theorem Direct.points (h : Direct s) :
    ∀ p ∈ stringToCodePoints s, p.val ≠ 91 ∧ p.val ≠ 92 := by
  change ∀ p ∈ (scan s.val).map Read.point, _
  unfold Direct at h
  generalize s.val = us at h ⊢
  induction us using scan.induct with
  | case1 => simp [scan]
  | case2 u =>
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact h u (.head _)
  | case3 u v us pairOk ih =>
    intro p m
    rw [scan,dite_eq_left pairOk,List.map_cons] at m
    rcases List.mem_cons.mp m with rfl|tail
    · have high : 65536 ≤ (pair u v pairOk).val := by unfold pair;simp;omega
      change (pair u v pairOk).val ≠ 91 ∧ (pair u v pairOk).val ≠ 92
      omega
    exact ih (fun w m => h w (.tail _ (.tail _ m))) p tail
  | case4 u v us pairNo ih =>
    intro p m
    rw [scan,dite_eq_right pairNo,List.map_cons] at m
    rcases List.mem_cons.mp m with rfl|tail
    · exact h u (.head _)
    exact ih (fun w m => h w (.tail _ m)) p tail

theorem Direct.input_free (h : Direct s) : Free (input (stringToCodePoints s)) := by
  rw [Free,AnnexAudit.Priority.spelled]
  constructor <;> intro mem <;> obtain ⟨p,m,eq⟩ := List.mem_map.mp mem
  · exact (h.points p m).1 eq
  exact (h.points p m).2 eq

theorem stop_bad (ns : List Nat) : walk .badStart ns = .badStart := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih

private theorem move {st : State} {p : CodePoint} {ps : Source}
    (safe : p.val ≠ 91 ∧ p.val ≠ 92)
    (start : st = .first ∨ st = .outside)
    (endOk : walk st (p.val :: ps.map Fin.val) ∈ [State.first, State.outside]) :
    advance st p.val = .outside := by
  rcases start with rfl|rfl
  · have star : p.val ≠ 42 := by
      intro eq
      rw [eq] at endOk
      change walk .badStart (ps.map Fin.val) ∈ _ at endOk
      rw [stop_bad] at endOk;contradiction
    simp [advance,safe]
  simp [advance,safe]

theorem admitted (safe : ∀ p ∈ xs, p.val ≠ 91 ∧ p.val ≠ 92)
    (complete : Closed xs) (ok : visible xs) : Clear xs := by
  suffices step : ∀ st, st = State.first ∨ st = .outside →
      walk st (xs.map Fin.val) ∈ [State.first,State.outside] →
      good st (xs.map Fin.val) = true → Clear xs from
    step _ (.inl rfl) complete (Bool.and_eq_true_iff.mp ok).2
  clear complete ok
  induction xs with
  | nil => simp [Clear]
  | cons p ps ih =>
    intro st start endOk read
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp read
    have now := move (safe p (.head _)) start (ps := ps) endOk
    have rest := ih (fun q m => safe q (.tail _ m)) _ (.inr now) endOk tail
    intro q m
    rcases List.mem_cons.mp m with rfl|h
    · change allowed st q.val = true at head
      rcases start with rfl|rfl <;> simp [allowed] at head ⊢ <;> grind
    exact rest q h

theorem printable_write (ne : xs ≠ [])
    (safe : ∀ p ∈ xs, p.val ≠ 91 ∧ p.val ≠ 92) (complete : Closed xs) :
    visible (xs.flatMap chunk) := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · cases xs with
    | nil => contradiction
    | cons p ps => rw [List.flatMap_cons,chunk];split <;> rfl
  suffices step : ∀ st, st = State.first ∨ st = .outside →
      walk st (xs.map Fin.val) ∈ [State.first,State.outside] →
      good st ((xs.flatMap chunk).map Fin.val) = true from step _ (.inl rfl) complete
  clear ne complete
  induction xs with
  | nil => intros;rfl
  | cons p ps ih =>
    intro st start closed
    have now := move (safe p (.head _)) start (ps := ps) closed
    have piece : Valid st ((chunk p).map Fin.val) .outside := by
      by_cases special : p.val ∈ [47,10,13,8232,8233]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at special
        obtain ⟨p,_⟩ := p
        dsimp only at special
        rcases special with rfl|rfl|rfl|rfl|rfl <;> rcases start with rfl|rfl <;> exact ⟨rfl,rfl⟩
      rw [chunk_same p special]
      refine ⟨?_,now⟩
      simp at special
      simp [good,allowed,special]
    rw [List.flatMap_cons,List.map_append,good_append,piece.1,piece.2]
    change walk (advance st p.val) (ps.map Fin.val) ∈ _ at closed
    rw [now] at closed
    exact ih (fun q m => safe q (.tail _ m)) _ (.inr rfl) closed

end Ecma262.RegExp.Reader.NestedRewrite

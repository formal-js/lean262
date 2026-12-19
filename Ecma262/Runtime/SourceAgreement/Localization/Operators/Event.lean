module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Head

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

def First (w : Bool) (ts : Stream) : Option (Stream × Token) → Prop
  | none => last w 1 ts = none
  | some (pre,t) => ∃ tail, ts = pre ++ t :: tail ∧ last w 1 pre = none ∧
      last w 1 (pre ++ [t]) ≠ none

private theorem earlier (h : last w 1 (xs ++ ys) = none) : last w 1 xs = none := by
  have localClaim (s : Cursor) (ts : Stream) (ok : (scan w s ts).last 1 = none) :
      s.last 1 = none := by
    induction ts generalizing s with
    | nil => exact ok
    | cons t tail ih =>
      rw [next] at ok
      have no := ih _ ok
      simp only [advance] at no
      split at no <;> first | contradiction | exact no
  rw [last,append] at h
  exact localClaim _ _ h

private theorem unequal (p : First w ts none) (q : First w ts (some (pre,t))) : False := by
  obtain ⟨tail,rfl,_,ne⟩ := q
  exact ne (earlier (ys := tail) (by rw [List.append_assoc];exact p))

private theorem prior (bad : last w 1 (pre ++ [t]) ≠ none) (ok : last w 1 xs = none)
    (eq : xs = pre ++ more) (e : t :: tail = more ++ body) : more = [] := by
  cases more with
  | nil => rfl
  | cons _ rest =>
    cases e
    rw [eq] at ok
    exact (bad (earlier (ys := rest) (by rw [List.append_assoc];exact ok))).elim

theorem First.unique (p : First w ts x) (q : First w ts y) : x = y := by
  rcases x with _|⟨a,t⟩ <;> rcases y with _|⟨b,u⟩
  · rfl
  · exact (unequal p q).elim
  · exact (unequal q p).elim
  obtain ⟨xs,l,clear,bad⟩ := p
  obtain ⟨ys,r,clean,hit⟩ := q
  have eq := l.symm.trans r
  have same : a = b := by
    rcases List.append_eq_append_iff.mp eq with ⟨more,k,v⟩|⟨more,k,v⟩
    · cases prior bad clean k v
      simpa using k.symm
    · cases prior hit clear k v
      simpa using k
  cases same
  cases (List.cons.inj (List.append_cancel_left eq)).1
  rfl

structure Free (w : Bool) (ts : Stream) : Prop where
  zero : (scan w initial ts).level = 0
  ready : (scan w initial ts).mode ≠ .property
  clear : last w 1 ts = none

theorem free (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (align : Aligned w nt env) (enter : starts nt .need)
    (done : endMode nt = .complete) (low : 1 ≤ levelOf nt) : Free w ts := by
  obtain ⟨zero,mode⟩ := left p m align enter done
  exact ⟨zero,by rw [mode];decide,((contract p m align initial rfl enter).reduce low).stable 1
    (Nat.le_refl _)⟩

def marks (word : Word) :=
  [false,true].all fun w => [Mode.need,.complete,.generator].all fun m =>
    (action w m (identify word)).2 == 0

theorem event (p : Free w pre) (eq : spellingOf t = word) (yes : marks word)
    (tail : Stream) : First w (pre ++ t :: tail) (some (pre,t)) := by
  refine ⟨tail,rfl,p.clear,?_⟩
  have seen := List.all_eq_true.mp yes w (by cases w <;> decide)
  have ok : (scan w initial pre).mode ∈ [Mode.need,.complete,.generator] := by
    have ne := p.ready
    cases e : (scan w initial pre).mode <;> first | decide | exact (ne e).elim
  have zero := beq_iff_eq.mp (List.all_eq_true.mp seen _ ok)
  rw [last,append,next]
  change (advance _ _ _).last 1 ≠ none
  simp [advance,p.zero,eq,zero]

def whole (ts : Stream) :=
  (List.range ts.length).all fun n => n == 0 || depth (ts.take n) != 0

theorem atomic (h : Enclosure.Whole ts) : whole ts = true := by
  apply List.all_eq_true.mpr
  intro n mem
  have lt := List.mem_range.mp mem
  by_cases eq : n = 0
  · simp [eq]
  refine Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr ?_))
  intro balance
  have ne : ts.take n ≠ [] := by
    intro empty
    have k := congrArg List.length empty
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),List.length_nil] at k
    omega
  have empty := h.proper _ _ (List.take_append_drop _ _).symm ne balance
  have k := congrArg List.length empty
  simp at k
  omega

theorem compound (left : xs ≠ []) (zero : depth xs = 0) (right : ys ≠ []) :
    whole (xs ++ ys) = false := by
  apply Bool.eq_false_iff.mpr
  intro test
  have k := List.all_eq_true.mp test xs.length (by
    apply List.mem_range.mpr
    rw [List.length_append]
    have ne : ys.length ≠ 0 := fun h => right (List.length_eq_zero_iff.mp h)
    omega)
  simp [left,zero] at k

end Ecma262.Runtime.SourceAgreement.Localization.Operators

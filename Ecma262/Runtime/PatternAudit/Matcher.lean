module

public import Ecma262.RegExp.Input

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! A successful RegExp matcher returns the result of an actual continuation
call. Its direction proof and the capture array cardinality survive composition,
including the recursive algorithms for unbounded quantification. -/
namespace Ecma262.Runtime.PatternAudit
open RegExp

variable {m : Mode} {d : Direction} {f g : Matcher m d}

def Safe (f : Matcher m d) : Prop :=
  ∀ input x k z, f input x k = some (.ok z) →
    ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
      y.captures.length = x.captures.length ∧ k y h = some (.ok z)

theorem Safe.run (ok : Safe f) {input : List m.Character} {x z : MatchState input.length}
    (hit : runMatcher f input x = some (.ok z)) :
    d.advances x.index z.index ∧ z.captures.length = x.captures.length := by
  obtain ⟨y,h,n,e⟩ := ok _ _ _ _ hit
  cases e
  exact ⟨h,n⟩

theorem empty : Safe (m := m) (d := d) emptyMatcher :=
  fun _ x _ _ h => ⟨x,d.refl _,rfl,h⟩

theorem choice {a b : Option α} {z : α} (hit : (a <|> b) = some z) :
    a = some z ∨ b = some z := by
  cases a
  · exact Or.inr hit
  · exact Or.inl hit

theorem alternatives (a : Safe f) (b : Safe g) : Safe (matchTwoAlternatives f g) := by
  intro input x k z hit
  rcases choice (a := f input x k) (b := g input x k) hit with h|h
  · exact a _ _ _ _ h
  · exact b _ _ _ _ h

theorem sequence' (a : Safe f) (b : Safe g) : Safe (thenMatch f g) := by
  intro input x k z hit
  unfold thenMatch at hit
  obtain ⟨y,h,n,ih⟩ := a _ _ _ _ hit
  obtain ⟨u,t,l,eq⟩ := b _ _ _ _ ih
  exact ⟨u,Direction.trans h t,l.trans n,eq⟩

theorem sequence (a : Safe f) (b : Safe g) : Safe (matchSequence f g) := by
  cases d
  · exact sequence' a b
  · exact sequence' b a

theorem capturing (i : Nat) (a : Safe f) : Safe (capture i f) := by
  intro input x k z hit
  unfold capture at hit
  obtain ⟨y,h,n,eq⟩ := a _ _ _ _ hit
  dsimp only at eq
  split at eq
  · refine ⟨_,_,?_,eq⟩
    simp [n]
  · cases eq

private theorem repetition (a : Safe f) (base count : Nat) (greedy : Bool)
    (input : List m.Character) (lo : Nat) (hi : Option Nat) (x : MatchState input.length)
    (k : Continuation d x) (z : MatchState input.length)
    (hit : repeatMatcher f base count greedy input lo hi x k = some (.ok z)) :
    ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
      y.captures.length = x.captures.length ∧ k y h = some (.ok z) := by
  rw [repeatMatcher] at hit
  split at hit
  · exact ⟨x,d.refl _,rfl,hit⟩
  extract_lets more at hit
  have go (yes : more () = some (.ok z)) :
      ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
        y.captures.length = x.captures.length ∧ k y h = some (.ok z) := by
    unfold more at yes
    obtain ⟨y,h,n,eq⟩ := a _ _ _ _ yes
    dsimp only at eq
    split at eq
    · contradiction
    · obtain ⟨u,t,l,done⟩ := repetition a base count greedy input (lo-1)
        (hi.map (·-1)) y _ z eq
      exact ⟨u,Direction.trans h t,l.trans (by simpa [clearCaptures] using n),done⟩
  split at hit
  · exact go hit
  split at hit
  · rcases choice hit with y | y
    · exact go y
    · exact ⟨x,d.refl _,rfl,y⟩
  · rcases choice hit with y | y
    · exact ⟨x,d.refl _,rfl,y⟩
    · exact go y
termination_by lo + d.remaining input.length x.index
decreasing_by exact Direction.decreases y.bounded h (by assumption)

theorem quant (a : Safe f) (q : Quantifier) (base count : Nat) :
    Safe (quantified f q base count) :=
  fun input => repetition a base count q.greedy input q.minimum q.maximum

theorem look {dir : Direction} {test : Matcher m dir} (ok : Safe test) (positive : Bool) :
    Safe (d := d) (lookaround test positive) := by
  intro input x k z hit
  unfold lookaround at hit
  split at hit
  · cases hit
  · rename_i y eq
    split at hit
    · exact ⟨{x with captures := y.captures},d.refl _,(ok.run eq).2,hit⟩
    · contradiction
  · split at hit
    · contradiction
    · exact ⟨x,d.refl _,rfl,hit⟩

theorem asserting (test : List m.Character → Nat → Bool) :
    Safe (m := m) (d := d) (assertion test) := by
  intro input x k z hit
  unfold assertion at hit
  split at hit
  · exact ⟨x,d.refl _,rfl,hit⟩
  · contradiction

theorem consuming (width : Nat) (test : List m.Character → Bool) :
    Safe (m := m) (d := d) (consume width test) := by
  intro input x k z hit
  unfold consume at hit
  split at hit
  · cases d <;> dsimp only at hit <;> split at hit <;> first | contradiction | exact ⟨_,_,by rfl,hit⟩
  · contradiction

theorem reference (record : Record m) (groups : List Nat) :
    Safe (d := d) (backreferenceMatcher record groups) := by
  intro input x k z hit
  unfold backreferenceMatcher at hit
  split at hit
  · cases hit
  · exact ⟨x,d.refl _,rfl,hit⟩
  · exact consuming (m := m) (d := d) _ _ input x k z hit

theorem charClass (record : Record m) (cs : CharSet m) (invert : Bool) :
    Safe (d := d) (classMatcher record cs invert) := by
  unfold classMatcher
  split
  · exact consuming _ _
  intro input x k z hit
  dsimp only at hit
  generalize List.reverse _ = widths at hit
  induction widths with
  | nil => contradiction
  | cons w ws ih =>
    rw [List.findSome?_cons] at hit
    split at hit
    · rename_i eq
      cases hit
      exact consuming (m := m) (d := d) _ _ input x k z eq
    · exact ih hit
end Ecma262.Runtime.PatternAudit

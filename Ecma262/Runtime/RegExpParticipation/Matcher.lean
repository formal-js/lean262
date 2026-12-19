module

public import Ecma262.Runtime.RegExpParticipation.Change

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

variable {f g : Matcher m d}

def Tracks (node : Node) (b : Nat) (f : Matcher m d) : Prop :=
  ∀ input x k z, f input x k = some (.ok z) →
    ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
      Change node b x.captures y.captures ∧ k y h = some (.ok z)

theorem Tracks.run (ok : Tracks node b f) {input : List m.Character} {x z : MatchState input.length}
    (hit : runMatcher f input x = some (.ok z)) : Change node b x.captures z.captures := by
  obtain ⟨_,_,law,eq⟩ := ok _ _ _ _ hit
  cases eq
  exact law

theorem Tracks.lift (idx : node.children[k]? = some child)
    (ok : Tracks child (start node b k) f) : Tracks node b f := by
  intro input x k z hit
  obtain ⟨_,_,law,eq⟩ := ok _ _ _ _ hit
  exact ⟨_,_,Change.lift idx law,eq⟩

theorem empty : Tracks node b (m := m) (d := d) emptyMatcher :=
  fun _ x _ _ h => ⟨x,d.refl _,Change.same,h⟩

theorem alternatives (a : Tracks node b f) (z : Tracks node b g) :
    Tracks node b (matchTwoAlternatives f g) := by
  intro input x k y hit
  rcases Ecma262.Runtime.PatternAudit.choice (a := f input x k) (b := g input x k) hit with h|h
  · exact a _ _ _ _ h
  · exact z _ _ _ _ h

theorem ordered (single : node.symbol ≠ some .Disjunction)
    (left : node.children[k]? = some x) (right : node.children[l]? = some y) (ne : k ≠ l)
    (a : Tracks x (start node b k) f) (z : Tracks y (start node b l) g) :
    Tracks node b (thenMatch f g) := by
  intro input u k v hit
  unfold thenMatch at hit
  obtain ⟨w,h,one,mid⟩ := a _ _ _ _ hit
  obtain ⟨t,p,two,eq⟩ := z _ _ _ _ mid
  exact ⟨t,Direction.trans h p,Change.disjoint single left right ne one two,eq⟩

theorem sequence (single : node.symbol ≠ some .Disjunction)
    (left : node.children[k]? = some x) (right : node.children[l]? = some y) (ne : k ≠ l)
    (a : Tracks x (start node b k) f) (z : Tracks y (start node b l) g) :
    Tracks node b (matchSequence f g) := by
  cases d
  · exact ordered single left right ne a z
  · exact ordered single right left (Ne.symm ne) z a

theorem capturing (mark : isCapturingGroup node = true) (a : Tracks node b f) :
    Tracks node b (capture b f) := by
  intro input x k z hit
  unfold capture at hit
  obtain ⟨y,h,law,eq⟩ := a _ _ _ _ hit
  dsimp only at eq
  split at eq
  · exact ⟨_,_,law.capture mark _,eq⟩
  · cases eq

private theorem repetition (a : Tracks node b f) (greedy : Bool)
    (input : List m.Character) (lo : Nat) (hi : Option Nat) (x : MatchState input.length)
    (k : Continuation d x) (z : MatchState input.length)
    (hit : repeatMatcher f b (count node) greedy input lo hi x k = some (.ok z)) :
    ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
      Repeated node b x.captures y.captures ∧ k y h = some (.ok z) := by
  rw [repeatMatcher] at hit
  split at hit
  · exact ⟨x,d.refl _,Repeated.same,hit⟩
  extract_lets more at hit
  have go (yes : more () = some (.ok z)) :
      ∃ (y : MatchState input.length) (h : d.advances x.index y.index),
        Repeated node b x.captures y.captures ∧ k y h = some (.ok z) := by
    unfold more at yes
    obtain ⟨y,h,n,eq⟩ := a _ _ _ _ yes
    dsimp only at eq
    split at eq
    · contradiction
    · obtain ⟨u,t,l,done⟩ := repetition a greedy input (lo-1) (hi.map (·-1)) y _ z eq
      exact ⟨u,Direction.trans h t,Repeated.more n l,done⟩
  split at hit
  · exact go hit
  split at hit
  · rcases Ecma262.Runtime.PatternAudit.choice hit with y|y
    · exact go y
    · exact ⟨x,d.refl _,Repeated.same,y⟩
  · rcases Ecma262.Runtime.PatternAudit.choice hit with y|y
    · exact ⟨x,d.refl _,Repeated.same,y⟩
    · exact go y
termination_by lo + d.remaining input.length x.index
decreasing_by exact Direction.decreases y.bounded h (by assumption)

theorem quant (a : Tracks node b f) (q : Quantifier) :
    Tracks node b (quantified f q b (count node)) := by
  intro input x k z hit
  obtain ⟨_,_,law,eq⟩ := repetition a q.greedy input q.minimum q.maximum x k z hit
  exact ⟨_,_,law.change,eq⟩

theorem look {dir : Direction} {test : Matcher m dir} (ok : Tracks node b test) (positive : Bool) :
    Tracks node b (d := d) (lookaround test positive) := by
  intro input x k z hit
  unfold lookaround at hit
  split at hit
  · cases hit
  · rename_i y eq
    split at hit
    · exact ⟨{x with captures := y.captures},d.refl _,ok.run (z := y) eq,hit⟩
    · contradiction
  · split at hit
    · contradiction
    · exact ⟨x,d.refl _,Change.same,hit⟩

theorem asserting (test : List m.Character → Nat → Bool) :
    Tracks node b (m := m) (d := d) (assertion test) := by
  intro input x k z hit
  unfold assertion at hit
  split at hit
  · exact ⟨x,d.refl _,Change.same,hit⟩
  · contradiction

theorem consuming (width : Nat) (test : List m.Character → Bool) :
    Tracks node b (m := m) (d := d) (consume width test) := by
  intro input x k z hit
  unfold consume at hit
  split at hit
  · cases d <;> dsimp only at hit <;> split at hit <;> first | contradiction | (refine ⟨_,_,?_,hit⟩;exact Change.same)
  · contradiction

theorem reference (record : Record m) (groups : List Nat) :
    Tracks node b (d := d) (backreferenceMatcher record groups) := by
  intro input x k z hit
  unfold backreferenceMatcher at hit
  split at hit
  · cases hit
  · exact ⟨x,d.refl _,Change.same,hit⟩
  · exact consuming (m := m) (d := d) _ _ input x k z hit

theorem charClass (record : Record m) (cs : CharSet m) (invert : Bool) :
    Tracks node b (d := d) (classMatcher record cs invert) := by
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

end Ecma262.Runtime.RegExpParticipation

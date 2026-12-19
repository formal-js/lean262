module

public import Ecma262.Runtime.RegExpParticipation.Intervals

@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

def Active (xs : List (Option α)) (i : Nat) := ∃ v, xs[i]? = some (some v)

/-- Any newly participating capture belongs to this subpattern. If
opposite alternatives both have participating captures afterwards, at
least one must already have been present in the starting state. -/
structure Change (node : Node) (b : Nat) (xs ys : List (Option α)) : Prop where
  frame : ∀ {i}, Active ys i → Active xs i ∨ Inside node b i
  split : ∀ {i j}, Apart node b i j → Active ys i → Active ys j → Active xs i ∨ Active xs j

variable {xs ys zs : List (Option α)}

theorem Change.same : Change node b xs xs :=
  ⟨fun a => Or.inl a,fun _ a _ => Or.inl a⟩

theorem Change.lift (idx : node.children[k]? = some child)
    (step : Change child (start node b k) xs ys) : Change node b xs ys := by
  refine ⟨fun a => (step.frame a).imp_right (fun p => p.up idx),?_⟩
  intro i j sep a z
  rcases step.frame a with old|first
  · exact .inl old
  rcases step.frame z with old|last
  · exact .inr old
  exact step.split (sep.down idx first last) a z

theorem Change.capture (mark : isCapturingGroup node = true) (done : Change node b xs ys) (v : α) :
    Change node b xs (ys.set b (some v)) := by
  have other {i : Nat} (ne : i ≠ b) (a : Active (ys.set b (some v)) i) : Active ys i := by
    simpa [Active,List.getElem?_set,Ne.symm ne] using a
  constructor
  · intro i a
    by_cases eq : i = b
    · subst i
      have positive : 0 < count node := by rw [count_eq];simp [marked,mark];omega
      exact .inr ⟨Nat.le_refl _,by omega⟩
    · exact done.frame (other eq a)
  · intro i j sep a z
    obtain ⟨p,q⟩ := sep.after_mark mark
    exact done.split sep (other p a) (other q z)

theorem Change.disjoint (single : node.symbol ≠ some .Disjunction)
    (left : node.children[k]? = some x) (right : node.children[l]? = some y)
    (ne : k ≠ l) (one : Change x (start node b k) xs ys)
    (two : Change y (start node b l) ys zs) : Change node b xs zs := by
  constructor
  · intro i a
    rcases (Change.lift right two).frame a with old|here
    · exact (Change.lift left one).frame old
    · exact .inr here
  · intro i j sep a z
    by_cases first : Inside x (start node b k) i
    · have last := (sep.same_side single left).mp first
      have p := (two.frame a).resolve_right (fun h => ne (sibling left first right h))
      have q := (two.frame z).resolve_right (fun h => ne (sibling left last right h))
      exact one.split (sep.down left first last) p q
    · exact ((Change.lift right two).split sep a z).imp (fun h => (one.frame h).resolve_right first)
        (fun h => (one.frame h).resolve_right (fun old => first ((sep.same_side single left).mpr old)))

theorem clear_active {x : MatchState n} (hit : Active (clearCaptures x b k).captures i) :
    Active x.captures i ∧ ¬(b ≤ i ∧ i < b+k) := by
  obtain ⟨v,yes⟩ := hit
  simp only [clearCaptures,List.getElem?_map,List.getElem?_zipIdx] at yes
  cases found : x.captures[i]? with
  | none => rw [found] at yes;contradiction
  | some a =>
    simp only [found,Option.map_some,Nat.zero_add,Option.some.injEq] at yes
    split at yes
    · contradiction
    · subst a;exact ⟨⟨_,found⟩,by assumption⟩

/-- Repetitions admit a stronger postcondition. Either the repetition
was skipped, or both old alternatives were cleared before its last
iteration. A previous iteration cannot contribute a stale capture. -/
structure Repeated (node : Node) (b : Nat) (xs ys : List (Option α)) : Prop where
  frame : ∀ {i}, Active ys i → Active xs i ∨ Inside node b i
  split : ∀ {i j}, Apart node b i j → Active ys i → Active ys j → Active xs i ∧ Active xs j

theorem Repeated.same : Repeated node b xs xs := ⟨fun a => Or.inl a,fun _ a z => ⟨a,z⟩⟩

theorem Repeated.change (h : Repeated node b xs ys) : Change node b xs ys :=
  ⟨h.frame,fun sep a z => .inl (h.split sep a z).1⟩

theorem Repeated.more {x : MatchState n} {ys zs : List (Option (CaptureRange n))}
    (first : Change node b (clearCaptures x b (count node)).captures ys)
    (rest : Repeated node b ys zs) : Repeated node b x.captures zs := by
  constructor
  · intro i a
    rcases rest.frame a with old|here
    · exact (first.frame old).imp_left (fun p => (clear_active p).1)
    · exact .inr here
  · intro i j sep a z
    obtain ⟨p,q⟩ := rest.split sep a z
    rcases first.split sep p q with old|old
    · exact ((clear_active old).2 sep.inside.1).elim
    · exact ((clear_active old).2 sep.inside.2).elim

end Ecma262.Runtime.RegExpParticipation

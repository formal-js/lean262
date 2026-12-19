module

public import Ecma262.Runtime.SourceAgreement.Localization.Spread

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Layouts Nesting Comma

def dots : List Nat := [46,46,46]
def assignment := Atom.call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await]
def spread := Atom.call .SpreadElement Holes.args
def layoutFor (direct isSpread : Bool) : List Atom :=
  if isSpread then (if direct then [.word dots,assignment] else [spread]) else [assignment]

def lengthsFor (direct isSpread : Bool) (n : Nat) : List Nat :=
  if direct && isSpread then [1,n-1] else [n]

def withDots : Stream → Bool
  | t :: _ => t.text.map Fin.val == dots
  | [] => false

structure Leaf (direct : Bool) (slots : List Atom) (xs : List Node) : Prop where
  noComma : Holes.Nonempty (xs.flatMap Node.span)
  inside : Hidden 1 (xs.flatMap Node.span)
  shape : slots = layoutFor direct (withDots (xs.flatMap Node.span))
  lengths : xs.map width = lengthsFor direct (withDots (xs.flatMap Node.span))
    (xs.flatMap Node.span).length

theorem assignment_plain (p : Licensed c .AssignmentExpression env ts rest xs) :
    withDots ts = false := by
  cases ts with
  | nil => rfl
  | cons t tail =>
    exact Bool.eq_false_iff.mpr fun h => excluded p rfl (.inl (beq_iff_eq.mp h))

theorem spread_begins (p : Licensed c .SpreadElement env ts rest xs) : withDots ts = true := by
  obtain ⟨row,m,h⟩ := layout rfl p
  change row ∈ [[.word dots,assignment]] at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,e,_⟩ := Holes.stripWord h
  rw [←p.span]
  exact beq_iff_eq.mpr e

private theorem ordinary (a : Fits c env [assignment] xs) : Leaf direct [assignment] xs := by
  unfold assignment at a
  cases a with
  | call s p more =>
    cases more
    have plain := assignment_plain p
    constructor
    · simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] using
        Holes.nonempty s p rfl
    · simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] using
        (summary p s).hidden (rank := 1) (by decide)
    · simp [Node.span,plain,layoutFor,assignment]
    · simp [Node.span,plain,lengthsFor,width]

private theorem indirect (a : Fits c env [spread] xs) : Leaf false [spread] xs := by
  unfold spread at a
  cases a with
  | call s p more =>
    cases more
    have flag := spread_begins p
    constructor
    · simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] using
        Holes.nonempty s p rfl
    · simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] using
        (summary p s).hidden (rank := 1) (by decide)
    · simp [Node.span,flag,layoutFor,spread]
    · simp [Node.span,lengthsFor,width]

theorem dots_hidden (h : Hidden 1 ts) (eq : t.text.map Fin.val = dots) : Hidden 1 (t :: ts) := by
  intro pre u post e zero level
  have rank : stamp t = (0,14) := by rw [stamp,eq];rfl
  cases pre with
  | nil =>
    cases e
    rw [rank] at level
    contradiction
  | cons v pre =>
    obtain ⟨rfl,same⟩ := List.cons.inj e
    rw [cons,rank] at zero
    exact h pre u post same (by simp at zero;exact zero) level

private theorem direct (a : Fits c env [.word dots,assignment] xs) :
    Leaf true [.word dots,assignment] xs := by
  obtain ⟨t,zs,rfl,eq,p⟩ := Holes.stripWord a
  have leaf := ordinary (direct := false) p
  have spread : withDots (t :: zs.flatMap Node.span) = true := beq_iff_eq.mpr eq
  constructor
  · refine ⟨List.cons_ne_nil _ _,?_⟩
    intro u tail e k
    obtain ⟨rfl,_⟩ := List.cons.inj e
    have bad := (beq_iff_eq.mp k).symm.trans eq
    contradiction
  · exact dots_hidden leaf.inside eq
  · simp only [List.flatMap_cons,Node.span,List.singleton_append,spread];rfl
  · rw [List.map_cons,leaf.lengths]
    simp only [List.flatMap_cons,Node.span,List.singleton_append,spread,lengthsFor]
    rfl

theorem leaf (h : Fits c env slots xs)
    (m : slots = layoutFor direct' flag) : Leaf direct' slots xs := by
  subst slots
  cases flag
  · exact ordinary h
  · cases direct'
    · exact indirect h
    · exact direct h

end Ecma262.Runtime.SourceAgreement.Localization.Spread

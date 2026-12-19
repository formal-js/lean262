module

public import Ecma262.Runtime.RegExpParticipation.Shape
public import Ecma262.Runtime.RegExpParticipation.Matcher

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

open Compilation
variable {annex : Bool} {cs : List (Compiler m)} {f : Compiler m}

def Position (tree node : Node) (path : List Nat) (b : Nat) : Prop :=
  ∀ rest, countLeftCapturingParensBefore tree (path ++ rest) =
    (countLeftCapturingParensBefore node rest).map (b + ·)

theorem Position.here (pos : Position tree node path b) :
    countLeftCapturingParensBefore tree path = some b := by
  simpa [countLeftCapturingParensBefore] using pos []

theorem Position.next (pos : Position tree node path b) (idx : node.children[k]? = some child) :
    Position tree child (path ++ [k]) (start node b k) := by
  intro rest
  rw [List.append_assoc,pos]
  simp only [List.singleton_append,countLeftCapturingParensBefore,idx,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,start,marked,before,count]
  cases countLeftCapturingParensBefore child rest <;> simp [Nat.add_assoc]

def Good (node : Node) (b : Nat) (out : Option (Matcher m d)) :=
  ∀ f, out = some f → Tracks node b f

theorem Good.none : Good node b (m := m) (d := d) .none := by intro _ eq;cases eq
theorem Good.pure {f : Matcher m d} (a : Tracks node b f) : Good node b (some f) := by
  rintro _ eq;cases eq;exact a
theorem Good.bind {u : Option α} {k : α → Option (Matcher m d)}
    (body : ∀ x, Good node b (k x)) : Good node b (u >>= k) := by
  cases u
  · exact Good.none
  · exact body _
theorem Good.more {dir : Direction} {u : Option (Matcher m dir)}
    {k : Matcher m dir → Option (Matcher m d)} {child : Node} {base : Nat}
    (one : Good child base u) (body : ∀ x, Tracks child base x → Good node b (k x)) :
    Good node b (u >>= k) := by
  cases u
  · exact Good.none
  · exact body _ (one _ rfl)

def Children (node : Node) (path : List Nat) (b : Nat) (cs : List (Compiler m)) :=
  ∀ {i f}, cs[i]? = some f → ∃ x, node.children[i]? = some x ∧
    ∀ r d, Good x (start node b i) (f (path ++ [i]) r d)

theorem Children.use (ok : Children node path b cs) (idx : cs[i]? = some f)
    (r : Record m) (d : Direction) : Good node b (f (path ++ [i]) r d) := by
  obtain ⟨_,loc,child⟩ := ok idx
  exact fun _ eq => Tracks.lift loc (child r d _ eq)

private theorem literal (r : Record m) (v : Nat) :
    Good node b (d := d) (characterMatcher r v) := by
  unfold characterMatcher
  split <;> split <;> first | exact Good.none | exact Good.pure (consuming _ _)

private theorem resolve' (annexB : Bool) (q : Request) (r : Record m) :
    Good node b (d := d) (Compilation.resolve annexB q r d) := by
  cases q <;> rw [Compilation.resolve]
  · exact Good.none
  · exact Good.bind fun _ => Good.pure (charClass _ _ _)
  · exact Good.bind fun _ => Good.pure (charClass _ _ _)

private theorem escape (code : ClassCode m) (pattern x : Node) (r : Record m)
    (ok : ∀ dir, Good node b (code r dir)) :
    Good node b (d := d) (escapeWith code pattern r x) := by
  unfold escapeWith
  split
  · exact Good.bind fun _ => Good.pure (reference _ _)
  · exact Good.bind fun _ => literal _ _
  · exact ok _
  · exact Good.bind fun _ => Good.bind fun _ => Good.pure (reference _ _)
  · exact Good.none

private theorem assertion' (ok : Children node path b cs) (r : Record m) :
    Good node b (compileAssertion path r d node cs) := by
  unfold compileAssertion
  split
  · exact ok.use (i := 0) rfl _ _
  · split
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.pure (asserting _)
    · exact Good.none
  · apply Good.more (ok.use (i := 1) rfl _ _)
    exact fun _ h => Good.pure (look h _)
  · exact Good.none

private theorem atom (code : ClassCode m) (r : Record m)
    (shape : Capturing node) (tag : node.symbol = some .Atom ∨ node.symbol = some .ExtendedAtom)
    (pos : Position tree node path b) (ok : Children node path b cs)
    (known : ∀ dir, Good node b (code r dir)) :
    Good node b (atomWith code tree path r d node cs) := by
  unfold atomWith
  split
  · exact known _
  · split
    · exact Good.pure (consuming _ _)
    · exact literal _ _
    · exact Good.none
  · split
    · exact literal _ _
    · exact Good.none
  · exact escape _ _ _ _ known
  · rename_i eq
    rw [pos.here]
    apply Good.more (ok.use (i := 1) rfl _ _)
    exact fun _ h => Good.pure (capturing (shape tag (by simp [eq])) h)
  · rename_i eq
    rw [pos.here]
    apply Good.more (ok.use (i := 2) rfl _ _)
    exact fun _ h => Good.pure (capturing (shape tag (by simp [eq])) h)
  · exact ok.use (i := 3) rfl _ _
  · exact ok.use (i := 5) rfl _ _
  · exact Good.none

private theorem emit_ok (r : Record m) (pos : Position tree node path b)
    (shape : Capturing node) (ok : Children node path b cs) :
    Good node b (emit tree annex node cs path r d) := by
  unfold emit step
  split
  · exact ok.use (i := 0) rfl _ _
  · exact ok.use (i := 0) rfl _ _
  · exact ok.use (i := 0) rfl _ _
  · apply Good.more (ok.use (i := 0) rfl _ _)
    intro _ one
    apply Good.more (ok.use (i := 2) rfl _ _)
    exact fun _ two => Good.pure (alternatives one two)
  · exact Good.pure empty
  · rename_i tag
    obtain ⟨_,left,one⟩ := ok (i := 0) rfl
    obtain ⟨_,right,two⟩ := ok (i := 1) rfl
    apply Good.more (one _ _)
    intro _ a
    apply Good.more (two _ _)
    exact fun _ z => Good.pure (sequence (by rw [tag];decide) left right (by decide) a z)
  · rename_i tag
    split
    · rename_i sub q eq
      obtain ⟨c,idx,known⟩ := ok (i := 0) rfl
      have markedZero : isCapturingGroup node = false := by
        cases node <;> simp [Node.symbol] at tag <;> cases tag <;> rfl
      have same : start node b 0 = b := by simp [start,before,marked,markedZero]
      have childEq : c = sub := by simpa [eq,eq_comm] using idx
      subst c
      rw [pos.here]
      apply Good.more (known _ _)
      intro _ matchSub
      rw [same] at matchSub
      refine Good.bind fun _ => Good.pure (Tracks.lift idx ?_)
      rw [same]
      exact quant matchSub _
    · exact Good.none
  · exact assertion' ok _
  · exact assertion' ok _
  · exact atom _ _ shape (.inl (by assumption)) pos ok fun _ => resolve' _ _ _
  · exact atom _ _ shape (.inr (by assumption)) pos ok fun _ => resolve' _ _ _
  · exact Good.none

theorem folded (shape : Shaped node) (pos : Position tree node path b) (r : Record m) :
    Good node b (node.fold (emit tree annex) path r d) := by
  induction node using Supplemental.childrenInduction generalizing path b r d with
  | step node ih =>
    rw [fold_eq]
    apply emit_ok r pos shape.captures
    intro i sub eq
    rw [List.getElem?_map] at eq
    cases found : node.children[i]? with
    | none => rw [found] at eq;contradiction
    | some c =>
      rw [found] at eq
      cases eq
      exact ⟨c,rfl,fun _ _ => ih c (List.mem_of_getElem? found)
        (shape.descend found) (pos.next found) _⟩

theorem compiled (shape : Shaped tree) {r : Record m} {f : PatternMatcher m}
    (ok : RegExp.compile tree annex r = some f) {input : List m.Character} {i : Nat}
    {hi : i ≤ input.length} {out : MatchState input.length}
    (hit : f input i hi = some (.ok out)) (apart : Apart tree 0 j k)
    (left : Active out.captures j) (right : Active out.captures k) : False := by
  have rootPos : Position tree tree [] 0 := by intro tail; simp
  unfold RegExp.compile at ok
  cases e : compileSubpattern tree annex [] r .forward with
  | none => rw [e] at ok;cases ok
  | some compiled =>
    rw [e] at ok
    cases ok
    unfold compilePattern at hit
    have law := (folded (annex := annex) (d := .forward) shape rootPos r _ e).run hit
    rcases law.split apart left right with bad | bad <;>
      simp [Active,List.getElem?_replicate] at bad

end Ecma262.Runtime.RegExpParticipation

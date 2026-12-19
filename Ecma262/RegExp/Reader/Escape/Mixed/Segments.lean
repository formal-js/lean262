module

public import Ecma262.RegExp.Reader.Escape.Ready

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Segments
open Grammar

/-- One run of a literal code point in the compiled shape. The point
is not assumed to fit the mode until CharacterMatcher checks it. -/
structure Run where
  point : Nat
  count : Nat
  deriving DecidableEq, Repr

def push (p n : Nat) : List Run → List Run
  | [] => [⟨p,n⟩]
  | r :: rs =>
    if p = r.point then ⟨p,n + r.count⟩ :: rs else ⟨p,n⟩ :: r :: rs

/-- Extract only literal concatenations and exact-count quantifiers
on literal atoms, in the forward direction. The accumulator keeps a
single copy of each maximal run, regardless of the magnitude of its
quantifiers. Invalid or nonliteral shapes do not yield an empty list. -/
def collect : Shape → List Run → Option (List Run)
  | .empty, tail => some tail
  | .literal (some x), tail => some (push x 1 tail)
  | .quantified (.literal (some x)) (some _) (some q) 0, tail =>
    if q.maximum = some q.minimum then some (push x q.minimum tail) else none
  | .sequence a b, tail => do collect a (← collect b tail)
  | _, _ => none

variable {m : Mode}

noncomputable def join (a b : Option (Matcher m .forward)) : Option (Matcher m .forward) := do
  return thenMatch (← a) (← b)

noncomputable def power (rec : Record m) (p n : Nat) : Option (Matcher m .forward) :=
  (characterMatcher rec p).map (fun atom => Runs.power atom n)

noncomputable def denotes (rec : Record m) : List Run → Option (Matcher m .forward)
  | [] => some emptyMatcher
  | r :: rs => join (power rec r.point r.count) (denotes rec rs)

theorem assoc (x y z : Option (Matcher m .forward)) :
    join x (join y z) = join (join x y) z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem join_empty (x : Option (Matcher m .forward)) :
    join x (some emptyMatcher) = x := by cases x <;> rfl

theorem empty_join (x : Option (Matcher m .forward)) :
    join (some emptyMatcher) x = x := by cases x <;> rfl

theorem append (rec : Record m) (p n : Nat) (rs : List Run) :
    denotes rec (push p n rs) = join (power rec p n) (denotes rec rs) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [push]
    split
    · rename_i eq
      subst p
      rw [denotes,denotes.eq_2 rec r rs,assoc]
      apply congrArg (fun x => join x (denotes rec rs))
      unfold power
      cases characterMatcher (d := .forward) rec r.point with
      | none => rfl
      | some atom => exact congrArg some (Runs.power_add atom n r.count).symm
    · rfl

theorem sound (rec : Record m) (s : Shape) {tail result : List Run}
    (ok : collect s tail = some result) :
    denotes rec result = join (s.denote rec .forward) (denotes rec tail) := by
  induction s generalizing tail result with
  | empty =>
    cases ok
    exact (empty_join _).symm
  | literal value =>
    cases value with
    | none => contradiction
    | some p =>
      cases ok
      rw [append]
      apply congrArg (fun x => join x (denotes rec tail))
      change power rec p 1 = characterMatcher (d := .forward) rec p
      unfold power
      cases characterMatcher (d := .forward) rec p <;> rfl
  | quantified atom base q count ih =>
    clear ih
    cases atom <;> try contradiction
    case literal value =>
      cases value <;> try contradiction
      cases base <;> try contradiction
      cases q <;> try contradiction
      cases count <;> try contradiction
      rename_i x i q
      rw [collect] at ok
      split at ok
      · rename_i eq
        cases ok
        cases q with
        | mk min max greedy =>
          change max = some min at eq
          subst max
          rw [append]
          apply congrArg (fun x => join x (denotes rec tail))
          change power rec x min = (characterMatcher (d := .forward) rec x).bind (fun body =>
            some (quantified body ⟨min,some min,greedy⟩ i 0))
          unfold power
          cases characterMatcher (d := .forward) rec x with
          | none => rfl
          | some atom => exact congrArg some (Runs.exact_count atom min i greedy).symm
      · contradiction
  | sequence a b iha ihb =>
    obtain ⟨next,h,e⟩ := Option.bind_eq_some_iff.mp ok
    rw [iha e,ihb h,assoc]
    rfl
  | _ => contradiction

def table (annex : Bool) (tree : Node) :=
  (shape annex tree).bind (fun s => collect s [])

theorem correct (rec : Record m) {annex : Bool} {tree : Node} {runs : List Run}
    (ok : table annex tree = some runs) :
    compile tree annex rec = (denotes rec runs).map (compilePattern rec) := by
  obtain ⟨s,form,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨entry,_,rfl⟩ := Option.map_eq_some_iff.mp form
  rw [compile,compileSubpattern,entry.property,sound rec _ eq,denotes,join_empty]
  cases Shape.denote rec .forward entry.val <;> rfl

theorem agree (rec : Record m) {annex : Bool} {a b : Node} {runs : List Run}
    (left : table annex a = some runs) (right : table annex b = some runs) :
    compile a annex rec = compile b annex rec := by
  rw [correct rec left,correct rec right]

end Ecma262.RegExp.Reader.Respell.Mixed.Segments

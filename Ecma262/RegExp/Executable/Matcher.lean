module

public import Ecma262.RegExp.Executable.Image
public import Ecma262.RegExp.Matcher

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Executable
variable {m : Mode} {s : CharSet m} {d : Direction}

/-- The target itself is its only preimage when IgnoreCase is false.
This branch does not iterate the character domain. -/
private def accepts (record : Record m) (v : View s) (actual : List m.Character) : Bool :=
  if record.ignoreCase then
    let fold := canonicalize m true
    @decide _ ((canonicalImage v).member (actual.map fold))
  else @decide _ (v.member actual)

private theorem accepts_iff (record : Record m) (v : View s) (actual : List m.Character) :
    accepts record v actual = true ↔
      ∃ xs, s.mem xs ∧ xs.map (canonicalize m record.ignoreCase) =
        actual.map (canonicalize m record.ignoreCase) := by
  unfold accepts
  cases h : record.ignoreCase with
  | true =>
    simp only [ite_true,decide_eq_true_eq]
    rfl
  | false =>
    have eq : canonicalize m false = id := by funext c; cases m <;> rfl
    simp [eq]

/-- One-character consumption, including inversion of ordinary classes. -/
private def single (record : Record m) (v : View s) (invert : Bool) : Matcher m d :=
  consume 1 fun xs => accepts record v xs != invert

private theorem single_eq (record : Record m) (v : View s) (invert : Bool)
    (only : s.onlyCharacters) :
    single (d := d) record v invert = characterSetMatcher record s invert := by
  classical
  unfold single characterSetMatcher
  congr 1
  funext actual
  dsimp only
  apply congrArg (fun b => b != invert)
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨xs,mem,eq⟩
    have len := only xs mem
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨a,mem,eq⟩
  · rintro ⟨a,mem,eq⟩
    exact ⟨[a],mem,eq⟩

/-- v-mode tries all viable lengths in descending order, including
zero. A failing continuation can expose a shorter match. -/
private def sequences (record : Record m) (v : View s) : Matcher m d := fun input x k =>
  ((List.range (d.remaining input.length x.index + 1)).reverse).findSome? fun width =>
    consume (m := m) (d := d) width (accepts record v) input x k

private theorem width_eq (input : List m.Character) (x : MatchState input.length)
    (fits : width ≤ d.remaining input.length x.index) :
    let j := match d with | .forward => x.index + width | .backward => x.index - width
    ((input.drop (min x.index j)).take width).length = width := by
  have bound := x.bounded
  cases d with
  | forward =>
    change width ≤ input.length - x.index at fits
    simp only [List.length_take,List.length_drop]
    omega
  | backward =>
    change width ≤ x.index at fits
    simp only [List.length_take,List.length_drop]
    omega

private theorem other_width (record : Record m) (v : View s) (only : s.onlyCharacters)
    (input : List m.Character) (x : MatchState input.length) (k : Continuation d x)
    (other : width ≠ 1) :
    consume (m := m) (d := d) width (accepts record v) input x k = none := by
  have miss (ys : List m.Character) (len : ys.length = width) : accepts record v ys = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨xs,mem,eq⟩ := (accepts_iff record v ys).mp yes
    have h := congrArg List.length eq
    simp only [List.length_map,only xs mem,len] at h
    exact other h.symm
  unfold consume
  split
  · rename_i fits
    dsimp only
    have bad := miss _ (width_eq input x fits)
    cases d <;> simp only at bad ⊢ <;> rw [bad] <;> rfl
  · rfl

private theorem sole_width (test : Nat → Option α) (only : ∀ i, i ≠ 1 → test i = none)
    (n : Nat) : (List.range (n+2)).reverse.findSome? test = test 1 := by
  induction n with
  | zero =>
    change [1,0].findSome? test = test 1
    simp [List.findSome?_cons,only 0 (by decide)]
    cases test 1 <;> rfl
  | succ n ih =>
    rw [List.range_succ,List.reverse_append]
    simp [only (n+2) (by omega),ih]

/-- No runtime decision of the universal predicate OnlyCharacters
is needed. If all members are singletons, every width except one
fails before calling the continuation. -/
private theorem sequences_single (record : Record m) (v : View s) (only : s.onlyCharacters) :
    sequences (d := d) record v = single record v false := by
  funext input x k
  let test := fun width =>
    consume (m := m) (d := d) width (accepts record v) input x k
  have one : ∀ i, i ≠ 1 → test i = none := fun _ => other_width record v only input x k
  have eq : single record v false input x k = test 1 := by simp [single,test]
  rw [eq]
  change (List.range (d.remaining input.length x.index + 1)).reverse.findSome? test = test 1
  cases h : d.remaining input.length x.index with
  | succ n => exact sole_width test one n
  | zero =>
    change [0].findSome? test = test 1
    rw [List.findSome?_singleton,one 0 (by decide)]
    simp [test,consume,h]

private theorem seq_eq (record : Record m) (v : View s) (sets : m = .unicodeSets) :
    sequences (d := d) record v = classMatcher record s false := by
  classical
  unfold classMatcher
  split
  · rename_i guard
    have only := guard.resolve_left (fun h => h sets)
    rw [sequences_single record v only,single_eq record v false only]
  · unfold sequences
    funext input x k
    dsimp only
    congr 1
    funext width
    congr 1
    funext actual
    exact Bool.eq_iff_iff.mpr ((accepts_iff record v actual).trans decide_eq_true_iff.symm)

/-- Executable class matching with an equality proof for the complete
continuation-passing matcher. A singleton certificate permits constant
width consumption even in UnicodeSets mode. -/
def matcher (record : Record m) (d : Direction) (v : View s) (invert : Bool)
    (ok : m = .unicodeSets → invert = false) :
    {fn : Matcher m d // fn = classMatcher record s invert} :=
  if sets : m = .unicodeSets then
    match v.unique with
    | some ⟨some x,h⟩ =>
      ⟨single record v false,by
        have only : s.onlyCharacters := by
          rw [(h x).mp rfl]
          exact CharSet.characters_only _
        rw [ok sets,← seq_eq record v sets,sequences_single record v only]⟩
    | _ => ⟨sequences record v,by rw [ok sets]; exact seq_eq record v sets⟩
  else
    ⟨single record v invert,by
      rw [single_eq record v invert (s.onlyCharacters_of_not_sets sets)]
      unfold classMatcher
      simp [sets]⟩

end Ecma262.RegExp.Executable

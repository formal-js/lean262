module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteFamily

@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite

def Position (root x : Node) (path : List Nat) : Prop :=
  ∀ tail, (countLeftCapturingParensBefore x tail).isSome = true →
    (countLeftCapturingParensBefore root (path ++ tail)).isSome = true

variable {root other x y : Node} {path : List Nat} {xs ys : List Node} {nt : NT}
    {ts us : Grammar.Stream} {e : Env}

theorem Position.here (x : Node) : Position x x [] := fun _ h => h

theorem Position.child (pos : Position root x path) {i : Nat} (get : x.children[i]? = some y) :
    Position root y (path ++ [i]) := by
  intro tail known
  rw [List.append_assoc]
  apply pos
  obtain ⟨n,ok⟩ := Option.isSome_iff_exists.mp known
  simp [countLeftCapturingParensBefore,get,ok]

theorem number (rel : Family root other) (a : Position root x path)
    (b : Position other y path) :
    countLeftCapturingParensBefore root path = countLeftCapturingParensBefore other path := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (a [] rfl)
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (b [] rfl)
  rw [List.append_nil] at hi hj
  rw [hi,hj,rel.before _ _ _ hi hj]

structure Safe (x y : Node) : Prop extends Family x y where
  check : ∀ k old new n, Family old new → checks k old n x = true → checks k new n y = true

/-- Shape agreement is contextual, so a quantified expression can
see every capture preceding it in the enclosing pattern. -/
structure Edit (x y : Node) : Prop extends Safe x y where
  shape : ∀ root other a path, Family root other → Position root x path → Position other y path →
    (describe root a x path).map Subtype.val = (describe other a y path).map Subtype.val

theorem Safe.fixed (node : Node) : Safe node node := by
  refine ⟨.refl node,?_⟩
  intro k old new n fam
  induction node using Supplemental.childrenInduction with
  | step node ih =>
    intro h
    obtain ⟨head,children⟩ := checks_iff.mp h
    refine checks_iff.mpr ⟨?_,fun child mem => ih child mem (children child mem)⟩
    have matchesAt (name : Node) : groupSpecifiersThatMatch old name = groupSpecifiersThatMatch new name := by
      unfold groupSpecifiersThatMatch;rw [fam.named]
    unfold validPatternNode at head ⊢
    split <;> first | exact head | rfl | (rw [← matchesAt];exact head)

theorem Pairs.check (ps : Pairs Safe xs ys) {k : Context} {n : Nat} (fam : Family root other)
    (h : ∀ x ∈ xs, checks k root n x = true) : ∀ y ∈ ys, checks k other n y = true := by
  induction ps with
  | nil => simp
  | cons p _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|tail
    · exact p.check _ _ _ _ fam (h _ (.head _))
    exact ih (fun x m => h _ (.tail _ m)) _ tail

theorem Safe.node (ng : nt ≠ .GroupSpecifier) (ps : Pairs Safe xs ys)
    (cap : isCapturingGroup (.production nt ts e xs) = isCapturingGroup (.production nt us e ys))
    (valid : ∀ a v old new n,
      validPatternNode a v old n (.production nt ts e xs) =
      validPatternNode a v new n (.production nt us e ys)) :
    Safe (.production nt ts e xs) (.production nt us e ys) := by
  refine ⟨Family.node ng (ps.map Safe.toFamily) cap,?_⟩
  intro k old new n fam h
  obtain ⟨head,children⟩ := checks_iff.mp h
  exact checks_iff.mpr ⟨(valid _ _ old new n).symm.trans head,ps.check fam children⟩

theorem Safe.valid (h : Safe (.production .Pattern ts e xs) (.production .Pattern us e ys))
    (k : Context) (set : e .UnicodeSetsMode = k.sets)
    (ok : validPattern k.annex (.production .Pattern ts e xs)) :
    validPattern k.annex (.production .Pattern us e ys) := by
  let old := Node.production .Pattern ts e xs
  let new := Node.production .Pattern us e ys
  change (if decide (countLeftCapturingParensWithin old < 2^32 - 1) && validGroupNames old then
      old.fold (fun n below => validPatternNode k.annex (e .UnicodeSetsMode) old
        (countLeftCapturingParensWithin old) n && below.all id) else false) = true at ok
  change (if decide (countLeftCapturingParensWithin new < 2^32 - 1) && validGroupNames new then
      new.fold (fun n below => validPatternNode k.annex (e .UnicodeSetsMode) new
        (countLeftCapturingParensWithin new) n && below.all id) else false) = true
  have same : Safe old new := h
  rw [set,same.count,same.validGroups] at ok
  rw [set]
  split <;> rename_i test
  · rw [ite_eq_left test] at ok
    exact same.check k old new _ same.toFamily ok
  · rw [ite_eq_right test] at ok;contradiction

end Ecma262.RegExp.Reader.NestedRewrite

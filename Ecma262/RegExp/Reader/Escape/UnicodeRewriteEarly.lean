module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewritePaths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {k : Context} {x x' y : Node} {e : Env} {ts us : Grammar.Stream}

def checks (k : Context) (pattern : Node) (count : Nat) (node : Node) :=
  node.fold fun n below => validPatternNode k.annex k.sets pattern count n && below.all id

theorem checks_iff {root node : Node} {n : Nat} :
    checks k root n node = true ↔ validPatternNode k.annex k.sets root n node = true ∧
      ∀ child ∈ node.children, checks k root n child = true := by
  unfold checks
  rw [folded]
  simp

private theorem local_increase (root node : Node) (n : Nat)
    (pass : validPatternNode k.annex k.sets root 0 node) :
    validPatternNode k.annex k.sets root n node := by
  unfold validPatternNode at pass ⊢
  split <;> first | exact pass | rfl | simp_all

/-- The old fragment proofs checked decimal escapes with the lowest
possible count. This remains sufficient for any enclosing pattern. -/
theorem Clean.check {node : Node} (h : Clean k node) (root : Node) (n : Nat) :
    checks k root n node := by
  have ok : checks k root 0 node := h.valid root
  clear h
  induction node using Supplemental.childrenInduction with
  | step node ih =>
    obtain ⟨head,children⟩ := checks_iff.mp ok
    exact checks_iff.mpr ⟨local_increase _ _ n head,fun child mem => ih child mem (children child mem)⟩

theorem Rewrite.unchanged (h : Rewrite k x x') (node : Node) (n : Nat) :
    checks k (branch ts e x y) n node = true → checks k (branch us e x' y) n node = true := by
  induction node using Supplemental.childrenInduction with
  | step node ih =>
    intro yes
    obtain ⟨head,children⟩ := checks_iff.mp yes
    refine checks_iff.mpr ⟨?_,fun child mem => ih child mem (children child mem)⟩
    unfold validPatternNode at head ⊢
    split <;> first | exact head | rfl | (rw [← h.matching (ts := ts)];exact head)

private theorem unfold_valid (mode : e .UnicodeSetsMode = k.sets) :
    validPattern k.annex (branch ts e x y) = true ↔
      ((decide (countLeftCapturingParensWithin (branch ts e x y) < 2^32 - 1) &&
        validGroupNames (branch ts e x y)) = true ∧
      checks k (branch ts e x y) (countLeftCapturingParensWithin (branch ts e x y)) x = true ∧
      checks k (branch ts e x y) (countLeftCapturingParensWithin (branch ts e x y)) y = true) := by
  let z := branch ts e x y
  change (if decide (countLeftCapturingParensWithin z < 2^32 - 1) && validGroupNames z then
      z.fold (fun n below => validPatternNode k.annex (e .UnicodeSetsMode) z
        (countLeftCapturingParensWithin z) n && below.all id) else false) = true ↔ _
  rw [mode]
  change (if decide (countLeftCapturingParensWithin z < 2^32 - 1) && validGroupNames z then
      true && [true && [checks k z (countLeftCapturingParensWithin z) x,true,
        checks k z (countLeftCapturingParensWithin z) y].all id].all id else false) = true ↔ _
  split <;> simp_all [z]

theorem Rewrite.valid (h : Rewrite k x x') (mode : e .UnicodeSetsMode = k.sets)
    (yes : validPattern k.annex (branch ts e x y)) :
    validPattern k.annex (branch us e x' y) := by
  rw [unfold_valid mode,counted h.old,h.validGroups (us := us)] at yes
  rw [unfold_valid mode,counted h.new]
  exact ⟨yes.1,Clean.check h.new _ _,h.unchanged _ _ yes.2.2⟩

end Ecma262.RegExp.Reader.UnicodeRewrite

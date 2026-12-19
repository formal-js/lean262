module

public import Ecma262.Runtime.SourceAgreement.Blocks.Rules

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar

private theorem reversed (d : Derivation c (productions c) ρ body ts rest)
    (ok : punctuation ts) :
    Row c ρ body (spelling (d.forest.flatMap Node.span)).reverse (d.forest.map shape) := by
  induction d with
  | done => exact .nil
  | chars | char | token | noLT | look => exact .unused rfl
  | skip _ ih => exact .skip (ih ok)
  | take _ ih => exact .take (ih ok)
  | @word text _ _ _ _ t eq _ ih =>
    subst text
    change Row _ _ _ (spelling (t :: _)).reverse (.terminal 1 :: _)
    simp only [spelling,List.flatMap_cons,List.reverse_append]
    exact .word (ih fun _ m => ok _ (.tail _ m))
  | @call nt r env args part after _ _ mem _ sub _ next first second =>
    let n := Shape.production nt (parameters (bindArgs c env args)) (sub.forest.map shape)
    have checked : Contract nt (bindArgs c env args) (spelling part).reverse n := by
      constructor
      · rintro (bad|rfl)
        · exact impossible bad mem sub ok
        · exact noExpression mem sub ok
      · intro member a active
        have children := first ok
        rw [List.append_cancel_right sub.forest_span] at children
        rw (occs := .pos [1]) [active] at children
        unfold n
        rw (occs := .pos [1]) [active]
        exact rule mem children member
    have more := second (fun t m => ok t (List.mem_append_right part m))
    simp only [Derivation.forest,List.flatMap_cons,List.map_cons,shape_production]
    change Row _ _ _ (spelling (part ++ _)).reverse (n :: _)
    simp only [spelling,List.flatMap_append,List.reverse_append]
    exact .call checked more

theorem top (p : Parse c goal [] ts) (ok : punctuation ts)
    (entry : goal = .Script ∨ goal = .Module) :
    Top (spelling ts).reverse (shape (root p)) (goal == .Module) := by
  have h := reversed p ok
  have span : p.forest.flatMap Node.span = ts := by simpa using p.forest_span
  have tree : p.forest = [root p] := by
    cases p with
    | call _ _ _ _ done => cases done; simp [Derivation.forest,root]
  rw [span,tree,List.map_cons,List.map_nil] at h
  generalize (spelling ts).reverse = w at h ⊢
  cases h with
  | unused => contradiction
  | call result done =>
    cases done
    rcases entry with rfl|rfl <;> exact result.meaning (by decide) false (inactive c _)

/-- The complete primary production structure on a stream in the fragment
is determined by its bracket and semicolon spelling. -/
theorem unique_raw (p : Parse c goal [] ts) (q : Parse c goal [] ts) (ok : punctuation ts)
    (entry : goal = .Script ∨ goal = .Module) : root p = root q := by
  obtain ⟨x,h,e⟩ := top p ok entry
  obtain ⟨y,k,f⟩ := top q ok entry
  cases Sequence.injective (h.symm.trans k)
  exact (spanned_root p).eq_of_shape (spanned_root q) (e.trans f.symm)
    (by rw [root_span,root_span])

end Ecma262.Runtime.SourceAgreement.Blocks

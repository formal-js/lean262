module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.ForInOf

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts

def sites := [NT.AwaitUsingDeclaration,.ForStatement,.ForInOfStatement]

/-- These three immediate layouts are determined even on raw trees,
before supplemental parsing, early errors or token provenance checks.
The statement body can contain arbitrary nested loops. -/
theorem stable (mem : nt ∈ sites) : Statements.Stable nt := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact awaitStable
  · exact classicStable
  · exact forInOfStable

theorem excludes (mem : nt ∈ sites) : ¬ Reachable.Diverges c w nt :=
  Statements.Stable.excludes (stable mem)

private def nameOf : Atom → Option NT
  | .call nt _ | .token nt _ => some nt
  | _ => none

private def tagged : Tag → Option NT
  | .call nt _ | .token nt => some nt
  | .word => none

private theorem names (f : Fits c env row xs) :
    (xs.map tag).map tagged = row.map nameOf := by
  rw [f.tags,List.map_map]
  have h : tagged ∘ Layouts.symbol c env = nameOf := by
    funext a
    cases a <;> rfl
  rw [h]

private def distinct (c : Config) (nt : NT) :=
  (rows c nt).all fun x => (rows c nt).all fun y =>
    x.map nameOf != y.map nameOf || x == y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem verified (c : Config) (mem : nt ∈ sites) : distinct c nt := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · rfl
  · rfl
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

/-- At these goals even the projected sequences of grammar atoms
coincide. This rules out conflicts for arbitrary filter parameters. -/
theorem safe (mem : nt ∈ sites) : Residual.Safe c n m d nt := by
  rintro _ ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩
  obtain ⟨tags,widths⟩ := stable mem p q
  rcases bad with ⟨diff,_⟩|⟨_,_,diff⟩
  · have h := List.all_eq_true.mp (List.all_eq_true.mp (verified c mem) _ l) _ r
    have eq := (names a).symm.trans ((congrArg (List.map tagged) tags).trans (names b))
    exact diff (beq_iff_eq.mp ((Bool.or_eq_true_iff.mp h).resolve_left (by
      rw [eq];simp)))
  · exact diff widths

end Ecma262.Runtime.SourceAgreement.Localization.ForSites

module

public import Ecma262.Runtime.SubstitutionAudit.Bounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open StringFn (replace getSubstitution matchPositions)
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

noncomputable def source : JSString := ⟨65 :: half.val,by
  have len : half.val.length = 2^52 := List.length_replicate
  rw [List.length_cons,len]; decide⟩

private theorem source_length : source.val.length = 2^52 + 1 := by
  have len : half.val.length = 2^52 := List.length_replicate
  change ((65 : Unit16) :: half.val).length = _
  rw [List.length_cons,len]

private theorem only_hit (all : Bool) : hits source (lit "A") all = [0] := by
  have yes : source.indexOf (lit "A") 0 = some 0 := by
    apply first.mpr
    refine ⟨Nat.le_refl _,⟨?_,rfl⟩,fun _ _ lt => by omega⟩
    rw [source_length]; decide
  cases all
  · simp [hits,yes]
  have miss : source.indexOf (lit "A") 1 = none := by
    apply absent.mpr
    intro j lo here
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    have mem : (65 : Unit16) ∈ (source.val.drop (1+k)).take 1 := by
      have eq : (source.val.drop (1+k)).take 1 = [65] := here.2
      simp [eq]
    rw [← List.drop_drop] at mem
    have impossible : (65 : Unit16) ∈ half.val :=
      List.mem_of_mem_drop (List.mem_of_mem_take mem)
    have := (List.mem_replicate.mp impossible).2
    exact absurd this (by decide)
  simp only [hits,ite_true]
  rw [matchPositions,yes]
  change 0 :: matchPositions source (lit "A") 1 = _
  rw [matchPositions,miss]

theorem suffix_ref (matched s : JSString) (pos : Nat) (caps : Captures) :
    units matched s pos caps [36,39] =
      s.val.drop (min (pos + matched.val.length) s.val.length) := by
  rw [units]
  change s.val.drop (min (pos + matched.val.length) s.val.length) ++
    units matched s pos caps [] = _
  rw [units,List.append_nil]

theorem suffix_units : units (lit "A") source 0 [] [36,39] = half.val := by
  rw [suffix_ref]
  have n : min (0 + (lit "A").val.length) source.val.length = 1 :=
    by rw [source_length]; decide
  rw [n]
  rfl

/-- Replacing the leading A with
the tail produces a legal substitution. Only the final append of the
original tail requires 2^53 units. Both methods hit exactly once. -/
theorem suffix_overflow (δ : Dispatch) (r : Realm) (h : Heap) (all : Bool) :
    Runs δ h (getSubstitution r (lit "A") source 0 [] none (lit "$'")) h (.ok half) ∧
    (¬ ∃ f answer, Runs δ h (replace r (.string source) (.string (lit "A"))
      (.string (lit "$'")) all) f answer) := by
  constructor
  · change run δ _ _ _ _
    rw [no_groups,concat_ok]
    exact ⟨rfl,suffix_units.symm⟩
  · rw [representable,result,only_hit,output,output]
    change ¬ ([] ++ units (lit "A") source 0 [] [36,39] ++ half.val).length < 2^53
    have len : half.val.length = 2^52 := List.length_replicate
    rw [List.nil_append,suffix_units,List.length_append,len]
    omega

end Ecma262.Runtime.SubstitutionAudit

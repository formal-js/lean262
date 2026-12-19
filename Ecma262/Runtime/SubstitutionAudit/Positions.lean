module

public import Ecma262.Runtime.StringMethods
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open StringFn

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {s needle : JSString} {start i : Nat}

def Occurs (s needle : JSString) (i : Nat) :=
  i + needle.val.length ≤ s.val.length ∧ (s.val.drop i).take needle.val.length = needle.val

def First (s needle : JSString) (start i : Nat) :=
  start ≤ i ∧ Occurs s needle i ∧ ∀ j, start ≤ j → j < i → ¬Occurs s needle j

theorem first : JSString.indexOf s needle start = some i ↔ First s needle start i := by
  rw [JSString.indexOf,List.find?_eq_some_iff_getElem]
  simp only [JSString.matchAt,beq_iff_eq,List.getElem_range',Nat.one_mul,
    List.length_range',Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨text,d,limit,rfl,prior⟩
    refine ⟨by omega,⟨by omega,text⟩,?_⟩
    intro j low high yes
    have n := prior (j-start) (by omega)
    rw [Nat.add_sub_of_le low] at n
    exact n yes.2
  · rintro ⟨lo,⟨hi,text⟩,prior⟩
    refine ⟨text,i-start,by omega,by omega,?_⟩
    intro j small eq
    exact prior _ (by omega) (by omega) ⟨by omega,eq⟩

theorem absent : JSString.indexOf s needle start = none ↔
    ∀ j, start ≤ j → ¬Occurs s needle j := by
  rw [JSString.indexOf_none_iff]
  exact ⟨fun no j low eq => no j low eq.1 eq.2,
    fun no j low hi eq => no j low ⟨hi,eq⟩⟩

/-- This is the full list required before a single replacement
callback may run. The next search skips the entire previous match,
or one UTF-16 unit when the match is empty. -/
inductive Matches (s needle : JSString) : Nat → List Nat → Prop
  | stop (last : ∀ j, a ≤ j → ¬Occurs s needle j) : Matches s needle a []
  | next (here : First s needle a p)
      (more : Matches s needle (p + max 1 needle.val.length) ps) :
      Matches s needle a (p::ps)

theorem positions (s needle : JSString) (start : Nat) :
    Matches s needle start (matchPositions s needle start) := by
  rw [matchPositions]
  split
  · exact .stop (absent.mp (by assumption))
  · rename_i hit
    exact .next (first.mp hit) (positions s needle _)
termination_by s.val.length + 1 - start
decreasing_by
  rename_i hit; have := index_bounds hit
  omega

theorem positions_iff : matchPositions s needle start = xs ↔ Matches s needle start xs := by
  constructor
  · rintro rfl
    exact positions s needle start
  · intro p
    induction p with
    | stop last => rw [matchPositions,absent.mpr last]
    | next here _ ih => rw [matchPositions,first.mpr here]; exact congrArg (List.cons _) ih

theorem Matches.exact (p : Matches s needle start xs) (mem : i ∈ xs) :
    start ≤ i ∧ Occurs s needle i ∧ Index.At (Number.ofInt i) i := by
  induction p with
  | stop => contradiction
  | next here _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · have := s.property
      have := here.2.1.1
      exact ⟨here.1,here.2.1,Index.at_ofInt _ (by omega)⟩
    · obtain ⟨bound,done⟩ := ih later
      have := here.1
      exact ⟨by omega,done⟩

theorem Matches.nonoverlap (p : Matches s needle start xs) :
    xs.Pairwise (fun i j => i < j ∧ i + needle.val.length ≤ j) := by
  induction p with
  | stop => exact .nil
  | next _ more ih =>
    refine .cons ?_ ih
    intro j mem
    have := (more.exact mem).1
    omega

theorem empty_positions (s : JSString) (start : Nat) :
    matchPositions s JSString.empty start = List.range' start (s.val.length + 1 - start) := by
  apply positions_iff.mpr
  by_cases enough : start ≤ s.val.length
  · rw [show s.val.length + 1 - start = (s.val.length - start) + 1 by omega,List.range'_succ]
    refine .next ⟨Nat.le_refl _,⟨enough,rfl⟩,fun _ lo hi => absurd lo (Nat.not_le.mpr hi)⟩ ?_
    change Matches s JSString.empty (start + 1) _
    rw [show s.val.length - start = s.val.length + 1 - (start+1) by omega]
    exact positions_iff.mp (empty_positions s (start+1))
  · rw [show s.val.length + 1 - start = 0 by omega,List.range'_zero]
    exact .stop fun j lo found => enough (Nat.le_trans lo found.1)
termination_by s.val.length + 1 - start
decreasing_by omega

end Ecma262.Runtime.SubstitutionAudit

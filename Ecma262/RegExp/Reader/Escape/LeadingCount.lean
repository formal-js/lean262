module

public import Ecma262.RegExp.Reader.Escape.LeadingParse

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed (grammar env)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ρ : Env} {rhs : List Atom} {ts rest : Grammar.Stream}
  {r : Rule} {nt : NT}

def absent (p : Nat) : Atom → Bool
  | .chars ps => !ps.contains p
  | _ => true

theorem missing {p : Nat} (d : Chart.D c ρ rhs ts rest) (safe : p ∉ spelling (d.forest.flatMap Node.span)) :
    rhs.all (absent p) = true := by
  induction d with
  | done => rfl
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih safe⟩
  | take _ ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mp (ih safe)).2⟩
  | char _ _ ih | word _ _ ih | token _ _ _ ih | call _ _ _ _ _ _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,
      List.mem_append,not_or] at safe
    exact Bool.and_eq_true_iff.mpr ⟨rfl,ih safe.2⟩
  | chars eq _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append] at safe
    change p ∉ spelling _ ++ spelling _ at safe
    rw [AnnexAudit.Priority.spelled,eq,List.mem_append,not_or] at safe
    exact Bool.and_eq_true_iff.mpr ⟨by simpa [absent] using safe.1,ih safe.2⟩

theorem lengthBound (d : Chart.D c ρ rhs ts rest) : d.forest.length ≤ rhs.length := by
  induction d <;> simp only [Derivation.forest,List.length_nil,List.length_cons] <;> omega

private theorem noCapture (rule : r ∈ productions c nt)
    (d : Chart.D c ρ r.rhs ts rest) (safe : 40 ∉ spelling (d.forest.flatMap Node.span) ∨
       41 ∉ spelling (d.forest.flatMap Node.span)) :
    isCapturingGroup (.production nt (d.forest.flatMap Node.span) ρ d.forest) = false := by
  have bound : (nt = .Atom ∨ nt = .ExtendedAtom) → r.rhs.length ≤ 2 := by
    have has : r.rhs.all (absent 40) || r.rhs.all (absent 41) := by
      exact Bool.or_eq_true_iff.mpr (safe.imp (missing d) (missing d))
    have may : r ∈ (productions c nt).filter (fun r => r.rhs.all (absent 40) || r.rhs.all (absent 41)) :=
      List.mem_filter.mpr ⟨rule,has⟩
    rintro (rfl|rfl)
    · have h : ((productions c .Atom).filter
        (fun r => r.rhs.all (absent 40) || r.rhs.all (absent 41))).all (·.rhs.length ≤ 2) := by
          simp only [productions]; first | rfl | split <;> rfl
      exact of_decide_eq_true (List.all_eq_true.mp h _ may)
    · have h : ((productions c .ExtendedAtom).filter
        (fun r => r.rhs.all (absent 40) || r.rhs.all (absent 41))).all (·.rhs.length ≤ 2) := by
          simp only [productions]; first | rfl | split <;> rfl
      exact of_decide_eq_true (List.all_eq_true.mp h _ may)
  have small := fun h => Nat.le_trans (lengthBound d) (bound h)
  by_cases kind : nt = .Atom ∨ nt = .ExtendedAtom
  · have size := small kind
    generalize d.forest = ns at size ⊢
    rcases kind with rfl|rfl <;> simp only [isCapturingGroup] <;> split <;> first | rfl | simp_all
  · rw [isCapturingGroup] <;> simp_all

theorem belowCount (x : Node) : countLeftCapturingParensWithin x =
    (isCapturingGroup x).toNat + (x.children.map countLeftCapturingParensWithin).sum := by
  have kids (xs : List Node) : Node.foldChildren
      (fun n below => (isCapturingGroup n).toNat + below.sum) xs = xs.map countLeftCapturingParensWithin := by
    induction xs with
    | nil => rfl
    | cons n ns ih =>
      rw [Node.foldChildren,ih]; rfl
  cases x <;> simp only [countLeftCapturingParensWithin,Node.fold,Node.children,kids] <;> rfl

theorem count (d : Chart.D c ρ rhs ts rest)
    (safe : 40 ∉ spelling (d.forest.flatMap Node.span) ∨ 41 ∉ spelling (d.forest.flatMap Node.span)) :
    (d.forest.map countLeftCapturingParensWithin).sum = 0 := by
  induction d with
  | done => rfl
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih safe
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,List.mem_append,
      not_or] at safe
    simp only [Derivation.forest,List.map_cons,List.sum_cons,ih (safe.imp And.right And.right)]
    rfl
  | token sub _ first second =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,List.mem_append,
      not_or] at safe
    have span := sub.forest_span
    rw [List.append_nil] at span
    have left := first (by rw [span,AnnexAudit.Priority.spelled];exact safe.imp (fun h => h.1.1) (fun h => h.1.1))
    have right := second (safe.imp And.right And.right)
    simp only [Derivation.forest,List.map_cons,List.sum_cons,right,Nat.add_zero]
    rw [belowCount,Node.children,left];rfl
  | call rule _ sub _ _ first second =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append,List.mem_append,
      not_or] at safe
    have span := List.append_cancel_right sub.forest_span
    have subSafe : 40 ∉ spelling (sub.forest.flatMap Node.span) ∨ 41 ∉ spelling (sub.forest.flatMap Node.span) :=
      by rw [span];exact safe.imp And.left And.left
    have left := first subSafe
    have right := second (safe.imp And.right And.right)
    have notGroup := noCapture rule sub subSafe
    rw [span] at notGroup
    simp only [Derivation.forest,List.map_cons,List.sum_cons,right,Nat.add_zero]
    rw [belowCount,Node.children]
    simp only [notGroup,Bool.toNat_false,Nat.zero_add]
    exact left

end Ecma262.RegExp.Reader.Leading.Inverse

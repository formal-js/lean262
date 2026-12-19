module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayState

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem checked_all (nt : NT) : checked nt = true := by
  cases nt <;> rfl

theorem main_rules {c : Config} (main : (c.annexB && !c.unicodePattern) = false)
    {nt : NT} (known : role nt ≠ .unknown) : productions c nt = productions {} nt := by
  cases nt <;> first | rfl | contradiction | (rw [productions,ite_eq_right (by rw [main];decide)];rfl)

variable {ts rest : Grammar.Stream} {c : Config} {ρ : Env} {nt : NT} {r : Rule}

theorem char_ok {cls : Class} {p : CodePoint} (valid : cls.accepts p = true) (s : State) :
    advance s p.val ∈ atom (.char cls) s := by
  by_cases any : cls = .any
  · subst cls
    cases s <;> first | exact member _ | exact .head _
  have safe : p.val ∉ [91,92,93] := by
    intro m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    obtain ⟨x,lt⟩ := p
    change x = 91 ∨ x = 92 ∨ x = 93 at m
    rcases m with rfl|rfl|rfl <;> cases cls <;> contradiction
  have e : atom (.char cls) s = outputs .neutral s := by cases cls <;> first | rfl | contradiction
  rw [e]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  cases s <;> first | exact member _ | (simp [outputs,advance,safe])

private theorem singleSource (d : Chart.D c ρ [.call .SourceCharacter []] ts rest) :
    ∃ p : CodePoint, Grammar.spelling (d.forest.flatMap Node.span) = [p.val] := by
  cases d with
  | call mem _ sub _ next =>
    cases next
    change _ ∈ rulesSourceCharacter at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,eq⟩ := Respell.Mixed.Inverse.source sub
    have span := List.append_cancel_right sub.forest_span
    rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
    simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
    rw [← span,AnnexAudit.Priority.spelled]
    exact ⟨p,rfl⟩

private theorem afterLook {b a} (d : Chart.D c ρ [.look b a,.call .SourceCharacter []] ts rest) :
    ∃ p : CodePoint, Grammar.spelling (d.forest.flatMap Node.span) = [p.val] := by
  cases d with | look _ next => exact singleSource next

private theorem guarded_rules (nt : NT) (yes : guarded nt = true) :
    nt = .PatternCharacter ∨ nt = .ClassAtomNoDash ∨ nt = .ClassSetCharacter := by
  unfold guarded at yes; split at yes <;> simp_all

theorem special (mem : r ∈ productions {} nt) (guard : guardCase nt r)
    (d : Chart.D c ρ r.rhs ts rest)
    (valid : r.check.holds c (Grammar.spelling (d.forest.flatMap Node.span)) = true)
    (s : State) : walk s (Grammar.spelling (d.forest.flatMap Node.span)) ∈ outputs (role nt) s := by
  rcases guarded_rules nt (Bool.and_eq_true_iff.mp guard).1 with rfl|rfl|rfl
  · change r ∈ rulesPatternCharacter at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,e⟩ := singleSource d
    rw [e] at valid ⊢
    change (!SyntaxCharacter.contains [p.val]) = true at valid
    simp [SyntaxCharacter] at valid
    change advance s p.val ∈ outputs .term s
    cases s <;> first | exact member _ | simp [advance,outputs,valid]
  · change r ∈ rulesClassAtomNoDash at mem
    rcases List.mem_cons.mp mem with rfl|last
    case inr => cases List.mem_singleton.mp last; contradiction
    obtain ⟨p,e⟩ := singleSource d
    rw [e] at valid ⊢
    change (![[92],[93],[45]].contains [p.val]) = true at valid
    simp at valid
    change advance s p.val ∈ outputs .classPart s
    by_cases h : p.val = 91 <;> cases s <;> first | exact member _ | simp [advance,outputs,valid,h]
  · change r ∈ rulesClassSetCharacter at mem
    simp only [rulesClassSetCharacter,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> try contradiction
    obtain ⟨p,e⟩ := afterLook d
    rw [e] at valid ⊢
    change (!ClassSetSyntaxCharacter.contains [p.val]) = true at valid
    simp [ClassSetSyntaxCharacter] at valid
    change advance s p.val ∈ outputs .classPart s
    cases s <;> first | exact member _ | simp [advance,outputs,valid]

theorem production (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs ts rest)
    (valid : r.check.holds c (Grammar.spelling (d.forest.flatMap Node.span)) = true)
    (s : State) (ih : walk s (Grammar.spelling (d.forest.flatMap Node.span)) ∈ sequence r.rhs s) :
    walk s (Grammar.spelling (d.forest.flatMap Node.span)) ∈ outputs (role nt) s := by
  rcases Bool.or_eq_true_iff.mp (checked_all nt) with unknown|all
  · rw [eq_of_beq unknown];exact member _
  by_cases unknown : role nt = .unknown
  · rw [unknown];exact member _
  rw [main_rules main unknown] at mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all r mem) with guard|yes
  · exact special mem guard d valid s
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp yes _ (member s)) with free|checked
  · rw [eq_of_beq free];exact member _
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ ih)

end Ecma262.RegExp.Reader.UnicodeDisplay

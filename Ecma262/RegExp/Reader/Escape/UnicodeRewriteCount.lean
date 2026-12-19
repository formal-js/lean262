module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplay

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Count
variable {c : Config} {nt : NT} {r : Rule} {ρ : Env} {ts rest : Grammar.Stream} {body : List Atom}

/-- Only the Annex B BMP AtomEscape rule consults the capture limit.
The test is over the generated rules and is independent of tree shape. -/
private theorem no_capture (main : (c.annexB && !c.unicodePattern) = false) (nt : NT) :
    (productions c nt).all (fun r => decide (r.check ≠ .capture)) = true := by
  cases nt <;> first | rfl | (rw [productions,ite_eq_right (by rw [main];decide)];rfl) | (rw [productions];split <;> rfl)

private theorem guard_eq (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (word : List Nat) (n : Nat) :
    r.check.holds {c with captureCount := n} word = r.check.holds c word := by
  have h := of_decide_eq_true (List.all_eq_true.mp (no_capture main nt) r mem)
  cases e : r.check <;> first | rfl | exact (h e).elim

theorem shift (main : (c.annexB && !c.unicodePattern) = false) (n : Nat)
    (d : Chart.D c ρ body ts rest) :
    Nonempty (Chart.D {c with captureCount := n} ρ body ts rest) := by
  induction d with
  | done => exact ⟨.done⟩
  | chars h _ ih => obtain ⟨d⟩ := ih; exact ⟨.chars h d⟩
  | word h _ ih => obtain ⟨d⟩ := ih; exact ⟨.word h d⟩
  | char h _ ih => obtain ⟨d⟩ := ih; exact ⟨.char h d⟩
  | noLT h _ ih => obtain ⟨d⟩ := ih; exact ⟨.noLT h d⟩
  | look h _ ih => obtain ⟨d⟩ := ih; exact ⟨.look h d⟩
  | take _ ih => obtain ⟨d⟩ := ih; exact ⟨.take d⟩
  | skip _ ih => obtain ⟨d⟩ := ih; exact ⟨.skip d⟩
  | token _ _ i j => obtain ⟨x⟩ := i; obtain ⟨y⟩ := j; exact ⟨.token x y⟩
  | @call nt r ρ args part tail _ _ mem on _ guard _ left right =>
    obtain ⟨x⟩ := left
    obtain ⟨y⟩ := right
    exact ⟨.call (nt := nt) (args := args) (r := r) (part := part) (ts := tail)
      (by rw [sameRules];exact mem) on x (by rw [guard_eq main mem];exact guard) y⟩

private theorem priority (main : (c.annexB && !c.unicodePattern) = false)
    (n : Nat) (chosen : firstMatch c (productions c) ρ nt ts r) :
    firstMatch {c with captureCount := n} (productions {c with captureCount := n}) ρ nt ts r := by
  intro yes
  obtain ⟨before,after,eq,prior⟩ := chosen yes
  refine ⟨before,after,(sameRules _ _ _).trans eq,?_⟩
  rintro other mem ⟨on,part,tail,split,ok,⟨d⟩⟩
  have h : other ∈ productions c nt := by rw [eq]; exact List.mem_append_left _ mem
  rw [guard_eq main h] at ok
  exact prior other mem ⟨on,part,tail,split,ok,shift (c := {c with captureCount := n}) main c.captureCount d⟩

/-- Transport also preserves the selected ordered alternative. This
uses both directions of the rule-domain equivalence, so increasing
the count cannot create an earlier eligible competitor. -/
theorem ordered_shift (main : (c.annexB && !c.unicodePattern) = false) (n : Nat)
    (d : Chart.D c ρ body ts rest) (ok : ordered d) :
    ∃ e : Chart.D {c with captureCount := n} ρ body ts rest, ordered e ∧ e.forest = d.forest := by
  induction d with
  | done => exact ⟨.done,trivial,rfl⟩
  | chars h _ ih =>
    obtain ⟨e,a,b⟩ := ih ok
    exact ⟨.chars h e,a,by simp [Derivation.forest,b]⟩
  | word h _ ih =>
    obtain ⟨e,a,b⟩ := ih ok
    exact ⟨.word h e,a,by simp [Derivation.forest,b]⟩
  | char h _ ih =>
    obtain ⟨e,a,b⟩ := ih ok
    exact ⟨.char h e,a,by simp [Derivation.forest,b]⟩
  | noLT h _ ih => obtain ⟨e,a,b⟩ := ih ok; exact ⟨.noLT h e,a,b⟩
  | look h _ ih => obtain ⟨e,a,b⟩ := ih ok; exact ⟨.look h e,a,b⟩
  | take _ ih => obtain ⟨e,a,b⟩ := ih ok; exact ⟨.take e,a,b⟩
  | skip _ ih => obtain ⟨e,a,b⟩ := ih ok; exact ⟨.skip e,a,b⟩
  | token _ _ i j =>
    obtain ⟨x,a,b⟩ := i ok.1
    obtain ⟨y,f,g⟩ := j ok.2
    exact ⟨.token x y,⟨a,f⟩,by simp [Derivation.forest,b,g]⟩
  | @call nt r ρ args part tail _ _ mem on _ guard next left right =>
    obtain ⟨first,inside,later⟩ := ok
    obtain ⟨x,a,b⟩ := left inside
    obtain ⟨y,f,g⟩ := right later
    refine ⟨.call (nt := nt) (args := args) (r := r) (part := part) (ts := tail)
      (by rw [sameRules];exact mem) on x (by rw [guard_eq main mem];exact guard) y,
      ?_,?_⟩
    · simp only [ordered]; exact ⟨priority main n first,a,f⟩
    simp only [Derivation.forest,g]
    exact congrArg (fun ns => Node.production nt part (bindArgs c ρ args) ns :: next.forest) b

end Count

end Ecma262.RegExp.Reader.UnicodeRewrite

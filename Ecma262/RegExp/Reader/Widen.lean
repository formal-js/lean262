module

public import Ecma262.RegExp.Reader.Priority

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

variable {c : Config} {env : Env} {src rest : Stream} {body : List Atom}

/-- Increasing the capture limit relaxes only the guard on a decimal
escape. Neither the productions nor parameter binding change. -/
theorem sameRules (c : Config) (n : Nat) (nt : NT) :
    productions {c with captureCount := n} nt = productions c nt := by
  cases nt <;> rfl

theorem relax (test : Condition) (word : List Nat) (limit : c.captureCount ≤ n)
    (ok : test.holds c word = true) :
    test.holds {c with captureCount := n} word = true := by
  cases test <;> try exact ok
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true ok) limit)

theorem widen (limit : c.captureCount ≤ n) (d : Chart.D c env body src rest) :
    ∃ e : Chart.D {c with captureCount := n} env body src rest, e.forest = d.forest := by
  induction d with
  | done => exact ⟨.done,rfl⟩
  | chars h _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.chars h e,by simp [Derivation.forest,eq]⟩
  | word h _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.word h e,by simp [Derivation.forest,eq]⟩
  | char h _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.char h e,by simp [Derivation.forest,eq]⟩
  | noLT h _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.noLT h e,eq⟩
  | look h _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.look h e,eq⟩
  | skip _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.skip e,eq⟩
  | take _ ih =>
    obtain ⟨e,eq⟩ := ih
    exact ⟨.take e,eq⟩
  | @call nt r ρ args part ts body rest mem enabled _ valid next sub tail =>
    obtain ⟨left,head⟩ := sub
    obtain ⟨right,more⟩ := tail
    have mem' := mem
    rw [← sameRules c n] at mem'
    exact ⟨.call mem' enabled left (relax _ _ limit valid) right,
      by
        simp only [Derivation.forest,more]
        exact congrArg (fun xs => Node.production nt part (bindArgs c ρ args) xs :: next.forest) head⟩
  | token _ _ sub tail =>
    obtain ⟨left,head⟩ := sub
    obtain ⟨right,more⟩ := tail
    exact ⟨.token left right,by simp [Derivation.forest,head,more]⟩

/-- Inclusive largest possible number of capturing groups after the
Pattern early-error check. -/
def maxCaptures : Nat := 2^32 - 2

theorem capture_bound (ok : validPattern annex tree = true) :
    countLeftCapturingParensWithin tree ≤ maxCaptures := by
  unfold validPattern at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i pass
      simp at pass
      unfold maxCaptures
      omega
    · contradiction
  · contradiction

theorem root_forest (d : Parse c nt args src) : d.forest = [root d] := by
  cases d with
  | call _ _ _ _ done =>
    cases done
    simp [Derivation.forest,root]

theorem accepted_wide (ok : accepted annex unicode sets named source tree) :
    ∃ d : Parse (config annex unicode named maxCaptures) .Pattern
        (arguments unicode sets named) (input source), root d = tree := by
  obtain ⟨count,d,_,rfl,eq,valid⟩ := ok
  have bound := capture_bound valid
  rw [← eq] at bound
  obtain ⟨e,eq'⟩ := widen (n := maxCaptures) bound d
  rw [root_forest e,root_forest d] at eq'
  exact ⟨e,(List.cons.inj eq').1⟩

end Ecma262.RegExp.Reader

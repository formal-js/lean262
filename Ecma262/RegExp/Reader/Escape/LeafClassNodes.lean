module

public import Ecma262.RegExp.Reader.Escape.LeafClassRow

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {root : Node} {c : Config}
    {n : Nat} {ts rest part : Grammar.Stream} {body : List Atom}

theorem class_result (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (known : role nt ≠ .unknown)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest)
    (ok : checks k root n (.production nt part ρ d.forest) = true)
    (flags : flagsOK k.sets (ρ .UnicodeMode) (ρ .UnicodeSetsMode) nt = true)
    (cs : Parts k r.rhs d.forest) :
    Result k nt (.production nt part ρ d.forest) := by
  have rule := mem
  rw [main_rules main known] at rule
  have here := (checks_iff.mp ok).1
  unfold Result
  split <;> try trivial
  all_goals
    first
    | exact primitive main mem d (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl))
    | exact unit_result (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)) rule cs
    | exact set_character rule cs (plain main mem rfl d)
    | exact string_result (by first | exact .inl rfl | exact .inr rfl) rule cs
    | exact bracket_result rule cs
    | exact property_total mem d ok
    | exact range_result (by first | exact .inl rfl | exact .inr rfl) rule
        (Bool.and_eq_true_iff.mp flags).1 here cs
    | exact set_interval rule cs here
    | exact disjunction rule flags cs
    | exact sets_result (by simp) rule cs

theorem requirement {xs : List Node}
    (h : Result k nt (.production nt part ρ xs)) :
    Required k.annex (mode k) (.production nt part ρ xs) := by
  unfold Required
  split <;> first | trivial | exact h | (rename_i e; cases e; exact h)



/-- Simultaneous induction over generated productions. The grammar
supplies the exact flags of both ordinary and Unicode-sets ranges, while
the syntax-directed checks supply range order and property validation. -/
theorem class_forest (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest)
    (safe : body.all EscapedRewrite.safeAtom = true)
    (rules : body.all (route k.sets (ρ .UnicodeMode) (ρ .UnicodeSetsMode)) = true)
    (ok : ∀ x ∈ d.forest, checks k root n x = true) :
    Parts k body d.forest ∧ ∀ x ∈ d.forest, Available k.annex (mode k) x := by
  induction d with
  | done => exact ⟨.nil,by simp [Derivation.forest]⟩
  | word | noLT | token => contradiction
  | look _ _ ih | skip _ ih =>
    obtain ⟨cs,compiled⟩ := ih (Bool.and_eq_true_iff.mp safe).2 (Bool.and_eq_true_iff.mp rules).2 ok
    exact ⟨by first | exact .look cs | exact .skip cs,compiled⟩
  | take _ ih =>
    obtain ⟨cs,compiled⟩ := ih safe rules ok
    exact ⟨.take cs,compiled⟩
  | chars _ _ ih | char _ _ ih =>
    obtain ⟨cs,compiled⟩ := ih (Bool.and_eq_true_iff.mp safe).2 (Bool.and_eq_true_iff.mp rules).2
      (fun x m => ok x (.tail _ m))
    refine ⟨by first | exact .chars cs | exact .char cs,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact available_iff.mpr ⟨trivial,by simp [Node.children]⟩
    exact compiled x m
  | @call nt rule e args piece ts body rest mem on sub _ tail first second =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨active,after⟩ := Bool.and_eq_true_iff.mp rules
    have known : role nt ≠ .unknown := by simpa [EscapedRewrite.safeAtom] using h
    obtain ⟨yes,below⟩ := forward main active mem on
    have good := ok _ (.head _)
    obtain ⟨parts,available⟩ := first (EscapedRewrite.safe_rule main known mem) below
      (checks_iff.mp good).2
    obtain ⟨following,more⟩ := second t after (fun x m => ok x (.tail _ m))
    have result := class_result main mem known sub good yes parts
    refine ⟨.call result following,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact available_iff.mpr ⟨requirement result,available⟩
    exact more x m

end Ecma262.RegExp.Reader.Leaf

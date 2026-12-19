module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteDerive

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

/-- A retained slice with no raw line breaks needs no class edits,
regardless of Unicode escape lookahead in the following pattern. -/
theorem untouched (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (safe : body.all safeAtom)
    (clean : NoBreak (spelling (d.forest.flatMap Node.span))) : d.forest.all intact = true := by
  induction d with
  | done => rfl
  | noLT | token | word => contradiction
  | skip _ ih | look _ _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2 clean
  | take _ ih => exact ih safe clean
  | chars _ _ ih | char _ _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Leaf.sp] at clean
    exact Bool.and_eq_true_iff.mpr ⟨rfl,ih (Bool.and_eq_true_iff.mp safe).2 (NoBreak.append.mp clean).2⟩
  | @call nt r _ _ part _ _ _ mem _ sub _ _ first second =>
    obtain ⟨active,after⟩ := Bool.and_eq_true_iff.mp safe
    have tag : role nt ≠ .unknown := by simpa [safeAtom] using active
    rw [Derivation.forest,List.flatMap_cons,Node.span,Leaf.sp] at clean
    obtain ⟨a,b⟩ := NoBreak.append.mp clean
    rw [← List.append_cancel_right sub.forest_span] at a
    rw [Derivation.forest,List.all_cons,Bool.and_eq_true,intact_iff]
    refine ⟨⟨?_,first (safe_rule main tag mem) a⟩,second after b⟩
    intro this
    have eq : nt = .CharacterClass := Option.some.inj this
    subst nt
    have route : Classes.follows [.outside] r.rhs .outside := by
      change _ ∈ rulesCharacterClass at mem
      rcases List.mem_cons.mp mem with rfl|last
      · rfl
      cases List.mem_singleton.mp last;rfl
    change good .outside (spelling part) = true
    rw [← List.append_cancel_right sub.forest_span]
    exact (Classes.sound main sub route a).1

theorem escape (main : (c.annexB && !c.unicodePattern) = false)
    (mode : ρ .UnicodeMode = true)
    (d : Chart.D c ρ escapeBody (part ++ rest) rest) :
    Edit (.production .Atom part ρ d.forest) (.production .Atom part ρ d.forest) ∧
      Valid .outside (spelling part) .outside := by
  apply preserve main mode escapeBody (.inl rfl) d
  refine (intact_iff _).mpr ⟨by simp [Node.symbol],?_⟩
  exact untouched main d rfl (noBreak_of_good (protected_body main d
    (s := .outside) (by rw [mode];rfl)).1)

end Ecma262.RegExp.Reader.ClassRewrite

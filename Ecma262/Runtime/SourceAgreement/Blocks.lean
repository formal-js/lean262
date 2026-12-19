module

public import Ecma262.Runtime.SourceAgreement.Blocks.Covers

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar Grammar.ASI SourceCode SourceRejection

theorem augmented (steps : Steps c goal args before ts out ms rs)
    (ok : punctuation ts) : punctuation out := by
  induction steps with
  | finish => exact ok
  | eof =>
    intro t m
    cases List.mem_singleton.mp m
    exact .inr (.inr rfl)
  | copy _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.head _)
    exact next (fun _ h => ok _ (.tail _ h)) t m
  | insert _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact .inr (.inr rfl)
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.head _)
    exact next (fun _ h => ok _ (.tail _ h)) t m

theorem unique (entry : goal = .Script ∨ goal = .Module) (a : Text c goal [] src t)
    (ok : punctuation t.span) (b : Text c goal [] src u) : t = u := by
  have syn : LexicalAudit.syntactic goal = true := by rcases entry with rfl|rfl <;> rfl
  cases a with
  | parsed lex p steps ref =>
    cases b with
    | parsed other q later next =>
      obtain ⟨_,_,_,rfl,rfl⟩ := LexicalDeterminism.unique_streams syn lex other p q steps later
      rw [restored_root p steps ref] at ok
      have punct := augmented steps ok
      rw [←unchanged p punct entry ref,←unchanged q punct entry next,unique_raw p q punct entry]

/-- It suffices to check the token condition on one primary derivation.
Any trivia is permitted, including comments and a hashbang. -/
theorem agreement {entry : Entry} {f : Features}
    (witness : Text (entry.config f) entry.goal [] src t) (ok : punctuation t.span) :
    Agreement entry f src := by
  have kind : entry.goal = .Script ∨ entry.goal = .Module := by
    cases entry <;> first | exact .inl rfl | exact .inr rfl
  apply unique_agreement
  intro x y a b
  exact (unique kind witness ok a.text).symm.trans (unique kind witness ok b.text)

theorem not_ambiguous {entry : Entry} {f : Features}
    (witness : Text (entry.config f) entry.goal [] src t) (ok : punctuation t.span) :
    ¬Ambiguous entry f src := by
  have kind : entry.goal = .Script ∨ entry.goal = .Module := by
    cases entry <;> first | exact .inl rfl | exact .inr rfl
  rintro ⟨x,y,a,b,ne⟩
  exact ne (congrArg shape ((unique kind witness ok a.text).symm.trans (unique kind witness ok b.text)))

end Ecma262.Runtime.SourceAgreement.Blocks

module

public import Ecma262.Runtime.SourceAgreement.Classification
public import Ecma262.Runtime.SourceAgreement.Localization.Unique

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar ASI SourceCode SourceRejection

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

/-- A genuine pair of distinct parse trees at the very same goal,
parameter list, and token interval, before any cover replacements. -/
def Fork (c : Config) (nt : NT) (args : List Argument) (ts : Stream) :=
  ∃ p q : Parse c nt args ts, root p ≠ root q

def SupplementalFork (c : Config) (ts : Stream) :=
  ∃ span, Interval ts span ∧ ∃ nt args, Expected nt args ∧ Fork c nt args span

theorem fork_iff : Fork c goal args ts ↔ ¬UniqueGoal c goal args ts := by
  constructor
  · rintro ⟨p,q,h⟩ same
    exact h (same p q)
  · intro failed
    apply Classical.byContradiction
    intro none
    exact failed fun p q => Classical.byContradiction fun ne => none ⟨p,q,ne⟩

theorem supplemental_iff : SupplementalFork c ts ↔ ¬UniqueSupplements c ts := by
  constructor
  · rintro ⟨span,part,nt,actual,enabled,fork⟩ unique
    exact fork_iff.mp fork (unique part enabled)
  · intro failed
    apply Classical.byContradiction
    intro none
    exact failed fun {span} part {nt actual} enabled =>
      Classical.byContradiction fun h => none ⟨span,part,nt,actual,enabled,fork_iff.mpr h⟩

/-- In the primary case both candidate parses must also satisfy the ASI
role checks for the actual insertions at their respective parse nodes. -/
def PrimaryFork (c : Config) (goal : NT) (args : List Argument)
    (original tokens : Stream) (marks : List Bool) :=
  ∃ p q : Parse c goal args tokens,
    Steps c goal args [] original tokens marks (roles .other p) ∧
    Steps c goal args [] original tokens marks (roles .other q) ∧ root p ≠ root q

/-- Fix any successful primary parse. Divergence in *any* two complete
alternatives forces a grammar fork on that very augmented stream.
No ambiguity can arise from ASI, restoration, or a choice to skip an
applicable cover. In the supplemental case the parameter list is one of
the ones actually used for the seven possible supplemental goals. -/
theorem localize (syn : LexicalAudit.syntactic goal = true)
    (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs src original marks)
    (p : Parse c goal args tokens)
    (steps : Steps c goal args [] original tokens marks (roles .other p))
    (left : RefinedText c goal args src x) (right : RefinedText c goal args src y) (ne : x ≠ y) :
    PrimaryFork c goal args original tokens marks ∨ SupplementalFork c tokens := by
  obtain ⟨a,sa,t,ra,rfl⟩ := (LexicalDeterminism.fixed_stream syn lex p steps).mp left
  obtain ⟨b,sb,u,rb,rfl⟩ := (LexicalDeterminism.fixed_stream syn lex p steps).mp right
  by_cases eq : root a = root b
  · apply Or.inr
    apply supplemental_iff.mpr
    intro det
    rw [←eq] at rb
    exact ne (congrArg (restoreSpans marks)
      (refinement_unique ra rb (spanned_root a) (by rw [root_span]; exact det)))
  · exact .inl ⟨a,b,sa,sb,eq⟩

theorem ambiguity (bad : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (PrimaryFork (entry.config f) entry.goal [] original tokens marks ∨
        SupplementalFork (entry.config f) tokens) ∧
      ∃ p : Parse (entry.config f) entry.goal [] tokens,
        Steps (entry.config f) entry.goal [] [] original tokens marks (roles .other p) := by
  obtain ⟨x,y,a,b,ne⟩ := bad
  have syn : LexicalAudit.syntactic entry.goal = true := by cases entry <;> rfl
  have first : (entry.goal == .Script || entry.goal == .Module) = true := by cases entry <;> rfl
  have unequal : x ≠ y := fun h => ne (congrArg shape h)
  cases a with
  | parsed lex p steps ref =>
    exact ⟨_,_,_,_,first ▸ lex,
      localize syn lex p steps (.parsed lex p steps ref) b unequal,p,steps⟩

/-- It suffices to prove unambiguity for complete primary parses and
for the seven supplemental goals on contiguous intervals of the primary
stream. In particular no separate facts about the early checks are needed
when these grammar hypotheses hold. -/
theorem agreement_of_unique {entry : Entry} {f : Features}
    (unique : ∀ {gs original tokens marks},
      Lexed (entry.config f) entry.goal [] [] true [] gs src original marks →
      ∀ p : Parse (entry.config f) entry.goal [] tokens,
      Steps (entry.config f) entry.goal [] [] original tokens marks (roles .other p) →
      ¬PrimaryFork (entry.config f) entry.goal [] original tokens marks ∧
        UniqueSupplements (entry.config f) tokens) : Agreement entry f src := by
  apply unambiguous
  intro bad
  obtain ⟨_,_,_,_,lex,h,p,s⟩ := ambiguity bad
  exact h.elim (unique lex p s).1 (fun fork => supplemental_iff.mp fork (unique lex p s).2)

end Ecma262.Runtime.SourceAgreement.Localization

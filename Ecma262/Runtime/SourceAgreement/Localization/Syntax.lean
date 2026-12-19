module

public import Ecma262.Runtime.SourceAgreement.Localization.Template

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar SourceRejection SourceCode

private theorem text (m : nt ∈ remainingText) (ps : Source) : ¬Fork c nt [] (input ps) := by
  simp only [remainingText,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Quoted.Fixed.noFork (Quoted.stringLiteral c) ps
  · exact Quoted.Fixed.noFork (Quoted.templateHead c) ps
  · exact Quoted.Fixed.noFork (Quoted.templateMiddle c) ps
  · exact Quoted.Fixed.noFork (Quoted.templateTail c) ps
  · exact Quoted.Fixed.noFork (Quoted.noSubstitution c) ps

/-- Uniqueness of lexical subtrees on *every* token category referenced
by the syntactic grammar, without assuming early errors were checked. -/
theorem noLexicalFork (c : Config) (w : Stream) : ¬LexicalFork c w := by
  intro fork
  obtain ⟨_,_,_,m,h⟩ := fork.text
  exact text m _ h

theorem tokenUnique (c : Config) (category : TokenCategory nt) (ps : Source) :
    UniqueGoal c nt [] (input ps) := by
  intro p q
  exact Classical.byContradiction fun ne =>
    noLexicalFork c [⟨ps,false,[]⟩] ⟨_,.head _,nt,category,p,q,ne⟩

theorem LocalFork.syntaxOnly (fork : LocalFork c w) : SyntaxFork c w :=
  fork.classify.resolve_left (noLexicalFork c w)

/-- For every script, module and eval entry, failure of static agreement
requires a direct syntactic conflict. Both alternatives have the same
augmented tokens and identical lexical subtrees. The witness retains
the suffix available to lookahead at the conflicting production. -/
theorem syntax_disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      SyntaxFork (entry.config f) tokens := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := disagreement h
  exact ⟨_,_,_,_,lex,p,bad.resolve_left (noLexicalFork _ _)⟩

theorem agreement_of_syntax {entry : Entry} {f : Features}
    (ok : ∀ {gs original tokens marks},
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks →
      ∀ p : Parse (entry.config f) entry.goal [] tokens,
      ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p) →
      ¬SyntaxFork (entry.config f) tokens) : Agreement entry f src := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,_,lex,⟨p,s⟩,h⟩ := syntax_disagreement bad
  exact ok lex p s h

end Ecma262.Runtime.SourceAgreement.Localization

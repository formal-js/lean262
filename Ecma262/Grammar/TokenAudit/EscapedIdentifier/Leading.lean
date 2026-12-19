module

public import Ecma262.Grammar.TokenAudit.FastIdentifier

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.EscapedName
open LexicalAudit RawName
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

theorem escaped (b : Bool) :
    lexical c (letter b) (92::src) rest ↔ lexical c .UnicodeEscapeSequence src rest := by
  rw [letter_iff,char_iff]
  constructor
  · rintro (⟨allowed,_⟩|yes)
    · exact (no_escape allowed rfl).elim
    · obtain ⟨mid,h,read⟩ := (seq _).mp yes
      cases (List.cons.inj ((TriviaAudit.fixed [92]).mp h)).2
      exact read
  · intro read
    exact .inr ((seq _).mpr ⟨src,(TriviaAudit.fixed [92]).mpr rfl,read⟩)

theorem unicode_start (h : lexical c .UnicodeEscapeSequence src rest) :
    ∃ tail, src = 117::tail := by
  rw [TriviaAudit.alternatives (body := [.chars [117],.call .Hex4Digits []])
    (other := [.chars [117,123],.call .CodePoint [],.chars [125]]) rfl] at h
  rcases h with h|h <;> obtain ⟨_,lead,_⟩ := (seq _).mp h
  · exact ⟨_,(TriviaAudit.fixed [117]).mp lead⟩
  · exact ⟨_,(TriviaAudit.fixed [117,123]).mp lead⟩

theorem nonempty (h : lexical c .IdentifierName [] rest) : False := by
  obtain ⟨mid,first,_⟩ := chain h
  rcases (letter_iff true).mp first with bare|esc
  · obtain ⟨r,_,m,_,_,d,_⟩ := Notation.alternative_iff.mp bare
    change r ∈ rulesIdentifierStartChar at m
    simp only [rulesIdentifierStartChar,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨d⟩ := (TriviaAudit.singleton (nt := .UnicodeIDStart) (src := [])
        (rest := mid) (body := [.char .idStart]) rfl).mp d
      change Derivation _ _ _ _ [] _ at d
      cases d
    · cases (TriviaAudit.fixed [36] (src := []) (rest := mid)).mp d
    · cases (TriviaAudit.fixed [95] (src := []) (rest := mid)).mp d
  · obtain ⟨_,lead,_⟩ := (seq _).mp esc
    cases (TriviaAudit.fixed [92]).mp lead

theorem nonemptyPrivate (h : lexical c .PrivateIdentifier src rest) :
    ∃ tail, src = 35::tail ∧ lexical c .IdentifierName tail rest := by
  rw [TriviaAudit.singleton (body := [.chars [35], .call .IdentifierName []]) rfl,seq _] at h
  obtain ⟨mid,lead,read⟩ := h
  exact ⟨_,(TriviaAudit.fixed [35]).mp lead,read⟩

def Lead (x : CodePoint) : Prop := x = 92 ∨ identifierCharAllowed true x

theorem leading (h : lexical c .IdentifierName (p::src) rest) : Lead p := by
  obtain ⟨_,first,_⟩ := chain h
  by_cases slash : p = 92
  · exact .inl slash
  · exact .inr (((raw true slash).mp first).1)

theorem eliminate (ok : Lead p) (c : Config) : ParseFailure.Closed c others p := by
  rcases ok with rfl|yes
  · rcases c with ⟨_|_,_|_,_⟩ <;> rfl
  · exact closed c yes

theorem noTrivia (lead : Lead p) : ¬trivia c (p::src) rest := by
  rintro (h|h|h|h|h) <;> exact ParseFailure.Closed.noLexical (eliminate lead c) (by decide) h

theorem noPrivateTrivia (lead : Lead p) : ¬trivia c (35::p::src) rest := by
  rcases lead with rfl|yes
  · rintro (h|h|h|h|h)
    all_goals try exact ParseFailure.Closed.noLexical (TriviaAudit.hashClosed c) (by decide) h
    obtain ⟨_,eq,_⟩ := TriviaAudit.hashbang.mp h
    exact (show (92 : CodePoint) ≠ 33 by decide) (List.cons.inj (List.cons.inj eq).2).1
  · exact privateKeep yes

private theorem only_of_closed {ns : List NT} (excluded : ParseFailure.Closed c ns p)
    (keep : ¬trivia c (p::src) rest) (inside : nt ∈ common)
    (check : ∀ goal, (common ++ extra goal).all (fun n => n == nt || ns.contains n) = true) :
    lexical c g.nt (p::src) rest ↔ lexical c nt (p::src) rest := by
  rw [token_iff keep]
  constructor
  · rintro ⟨n,m,h⟩
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (check g) n m) with eq|bad
    · rwa [←beq_iff_eq.mp eq]
    · exact (ParseFailure.Closed.noLexical excluded (List.contains_iff_mem.mp bad) h).elim
  · exact fun h => ⟨nt,List.mem_append.mpr (.inl inside),h⟩

theorem same (ok : Lead p) :
    lexical c g.nt (p::src) rest ↔ lexical c .IdentifierName (p::src) rest :=
  only_of_closed (eliminate ok c) (noTrivia ok) (by decide) (by intro g; cases g <;> rfl)

theorem samePrivate (ok : Lead p) :
    lexical c g.nt (35::p::src) rest ↔ lexical c .IdentifierName (p::src) rest :=
  (only_of_closed (TriviaAudit.hashClosed c) (noPrivateTrivia ok) (nt := .PrivateIdentifier)
    (by decide) (by intro g; cases g <;> rfl)).trans RawName.hash

end Ecma262.Grammar.TokenAudit.EscapedName

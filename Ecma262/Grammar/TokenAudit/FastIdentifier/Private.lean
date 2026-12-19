module

public import Ecma262.Grammar.TokenAudit.FastIdentifier.Names

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.RawName
open LexicalAudit
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

open TriviaAudit (hashClosed nonHash)

theorem privateKeep (ok : identifierCharAllowed true p) :
    ¬trivia c (35::p::tail) rest := by
  rintro (h|h|h|h|h)
  all_goals try exact ParseFailure.Closed.noLexical (hashClosed c) (by decide) h
  obtain ⟨_,eq,_⟩ := TriviaAudit.hashbang.mp h
  obtain rfl := (List.cons.inj (List.cons.inj eq).2).1
  contradiction

theorem hash : lexical c .PrivateIdentifier (35::src) rest ↔ lexical c .IdentifierName src rest := by
  rw [TriviaAudit.singleton (body := [.chars [35], .call .IdentifierName []]) rfl,seq _]
  constructor
  · rintro ⟨mid,lead,read⟩
    obtain rfl := (List.cons.inj ((TriviaAudit.fixed [35]).mp lead)).2
    exact read
  · exact fun read => ⟨src,(TriviaAudit.fixed [35]).mpr rfl,read⟩

theorem privateOnly (ok : identifierCharAllowed true p) :
    lexical c g.nt (35::p::tail) rest ↔ lexical c .IdentifierName (p::tail) rest := by
  rw [←hash,token_iff (privateKeep ok)]
  constructor
  · rintro ⟨n,m,h⟩
    rcases List.mem_append.mp m with a|b
    · simp only [common,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact h | exact (ParseFailure.Closed.noLexical (hashClosed c) (by decide) h).elim
    · have all : ∀ goal : Goal, (extra goal).all nonHash.contains = true := by
        intro goal; cases goal <;> rfl
      exact (ParseFailure.Closed.noLexical (hashClosed c)
        (List.contains_iff_mem.mp (List.all_eq_true.mp (all _) n b)) h).elim
  · intro h
    exact ⟨.PrivateIdentifier,List.mem_append.mpr (.inl (by decide)),h⟩

theorem privateLongest (start : identifierCharAllowed true p) (ok : Clean chunk)
    (endPos : Boundary rest) :
    Longest c g (35::p::(chunk ++ rest)) (35::p::chunk) rest := by
  exact ⟨rfl,List.cons_ne_nil _ _,(privateOnly start).mpr (recognized start ok),
    fun _ h => maximal start ok endPos ((privateOnly start).mp h),
    fun number => False.elim (ParseFailure.Closed.noLexical (hashClosed c) (by decide) number)⟩

end Ecma262.Grammar.TokenAudit.RawName

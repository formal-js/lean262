module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Blocked

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastPunctuation
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {c : Config} {g : Goal} {p : CodePoint} {tail rest : Source}

theorem no (guard : Safe g p tail) (mem : n ∈ excluded g) : ¬lexical c n (p :: tail) rest := by
  rintro ⟨d⟩
  exact impossible guard d (List.contains_iff_mem.mpr mem) rfl

theorem keep (guard : Safe g p tail) : ¬trivia c (p :: tail) rest := by
  rintro (h|h|h|h|h) <;> exact no guard (by cases g <;> decide) h

theorem only (guard : Safe g p tail) :
    lexical c g.nt (p :: tail) rest ↔ lexical c .Punctuator (p :: tail) rest ∨
      lexical c .DivPunctuator (p :: tail) rest ∨ lexical c .RightBracePunctuator (p :: tail) rest := by
  rw [token_iff (keep guard)]
  constructor
  · rintro ⟨n,m,h⟩
    have checked : ∀ goal, (common ++ extra goal).all (fun nt =>
        (excluded goal).contains nt ||
          [NT.Punctuator,.DivPunctuator,.RightBracePunctuator].contains nt) = true := by
      intro goal; cases goal <;> rfl
    have yes := List.all_eq_true.mp (checked _) _ m
    simp only [Bool.or_eq_true_iff,List.contains_iff_mem,List.mem_cons,List.not_mem_nil] at yes
    rcases yes with bad|rfl|rfl|rfl|bad
    · exact (no guard bad h).elim
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · contradiction
  · rintro (h|h|h)
    · exact ⟨_,List.mem_append.mpr (.inl (by decide)),h⟩
    · refine ⟨_,List.mem_append.mpr (.inr (List.contains_iff_mem.mp (guard.slash ?_))),h⟩
      obtain ⟨part,eq,mem⟩ := div_iff.mp h
      cases part with
      | nil => contradiction
      | cons q qs =>
        obtain ⟨rfl,_⟩ := List.cons.inj eq
        simp only [List.map_cons,List.mem_cons,List.not_mem_nil,List.cons.injEq] at mem
        rcases mem with h|h|bad
        · exact h.1
        · exact h.1
        · contradiction
    · refine ⟨_,List.mem_append.mpr (.inr (List.contains_iff_mem.mp (guard.curly ?_))),h⟩
      rw [(List.cons.inj (brace_iff.mp h)).1]; rfl

def table : List (List Nat) := other ++ ([[47],[47,61]] ++ [[125]])

theorem spelling (guard : Safe g p tail) (plain : ¬ (p = 63 ∧ tail.head? = some 46)) :
    lexical c g.nt (p :: tail) rest ↔
      ∃ part : Source, p :: tail = part ++ rest ∧ part.map Fin.val ∈ table := by
  rw [only guard,punctuator_iff,div_iff,fixed (table := [[125]]) rfl]
  have skip : p :: tail ≠ 63 :: 46 :: rest := by
    intro eq
    exact plain ⟨(List.cons.inj eq).1, by rw [(List.cons.inj eq).2]; rfl⟩
  simp only [skip,false_and,false_or,table,List.mem_append,and_or_left,exists_or]

end Ecma262.Grammar.TokenAudit.FastPunctuation

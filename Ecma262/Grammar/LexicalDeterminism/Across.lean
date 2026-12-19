module

public import Ecma262.Grammar.LexicalDeterminism.Tests

@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI

/-- The decision to recheck the prefix is independent of either tail.
A semicolon cannot complete any two-token lookahead. -/
theorem across_iff (before : Stream) (u t : Token) (left right : Stream) :
    across (before ++ [u]) t = false ↔ Stable u (t :: left) (semi :: right) := by
  have never : ∀ p : Pair, p.matches u (semi :: right) = false := by
    intro p
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,_,_,eq,w,_⟩ := (Pair.match_iff ..).mp hit
    cases eq
    cases p <;> contradiction
  have next := stable_cons u t [] left
  simp only [across,List.getLast?_append,List.getLast?_singleton,Option.or,Option.any_some,
    List.any_eq_false,Stable,never]
  constructor
  · intro h p
    rw [←next p]
    apply Bool.eq_false_iff.mpr
    apply h p
    cases p <;> simp
  · intro h p _
    exact Bool.eq_false_iff.mp ((next p).trans (h p))

/-- For every generated syntactic production, all observations made
before the insertion agree whenever the adjacent pair test is negative.
The prefix preceding that pair and both continuations are arbitrary. -/
theorem earlier_look (syn : LexicalAudit.syntactic nt = true) (member : r ∈ productions c nt)
    (guard : Atom.look b alts ∈ r.rhs)
    (unchanged : across (before ++ [u]) t = false)
    (prior left right : Stream) :
    alts.any (fun seq => ahead seq (prior ++ u :: t :: left)) =
      alts.any (fun seq => ahead seq (prior ++ u :: semi :: right)) :=
  look_unchanged (List.all_eq_true.mp (valid_rule syn member) _ guard) prior
    (.inl ((across_iff before u t left right).mp unchanged))

end Ecma262.Grammar.LexicalDeterminism

module

public import Ecma262.Runtime.DynamicEarlyAuditEndsPlain

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar

variable {x : CodePoint} {xs : Source}

theorem StartGuard.of_head (chars : x.val ∉ [34,39,96,125])
    (block : ∀ post, x :: xs ≠ 47 :: 42 :: post) : StartGuard x xs where
  templates := ⟨fun e => chars (by simp [e]),fun e => chars (by simp [e])⟩
  comments := block
  strings quote _ := by rcases quote with e|e <;> exact (chars (by simp [e])).elim

theorem StartGuard.contained (c : Config) (rest : Source) (h : StartGuard x xs) :
    Contained c (x :: xs) (10 :: 41 :: rest) := by
  intro g chunk after step
  exact h.recognition (g := g) step.recognized

/-- Only the initial code point and, for slash, the next code point are
tested. The remainder may contain arbitrary delimiters and line breaks. -/
theorem contained_start (c : Config) (rest : Source) (chars : x.val ∉ [34,39,96,125])
    (block : ∀ post, x :: xs ≠ 47 :: 42 :: post) :
    Contained c (x :: xs) (10 :: 41 :: rest) :=
  StartGuard.contained c rest (.of_head chars block)

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary

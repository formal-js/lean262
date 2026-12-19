module

public import Ecma262.Runtime.DynamicEarlyAuditCuts
public import Ecma262.Runtime.DynamicEarlyAuditCutsTokens

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts.Boundaries
open Grammar SourceCode ASI UTF16

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {body : JSString} {pm bm : List Bool}
    {shape : RawShape c k out xs} {s : DynamicSource k params body}
    (h : Boundaries shape s pm bm)
include h

/-- Even with an empty body, the input before the final comment and
whitespace sequence is a copied token (at minimum the opening brace).
No emitted token can absorb the final LF at its own end. -/
theorem closing_lf : ∃ pre : Source, shape.closeBrace.leading = pre ++ [10] := by
  obtain ⟨_,lex⟩ := h.before_body
  have no := raw_noLF (part := written bm shape.body) lex.scan
    (fun _ e => List.mem_append_left _ e)
  have last := congrArg List.getLast? h.barrier
  rw [Grammar.DynamicEarlyAudit.body_points] at last
  apply List.getLast?_eq_some_iff.mp
  simp only [List.getLast?_append] at last
  cases tail : shape.closeBrace.leading.getLast? with
  | some p => rw [tail] at last; exact last.symm
  | none =>
    rw [tail] at last
    cases bodyEnd : (rawTokens (written bm shape.body)).getLast? with
    | none =>
      rw [bodyEnd] at last
      exact (by decide : (some (10 : CodePoint)) ≠ some 123) last |>.elim
    | some p =>
      rw [bodyEnd] at last
      exact (no (bodyEnd.trans last.symm)).elim

theorem closing_line : shape.closeBrace.lineBefore = true := by
  obtain ⟨_,eq⟩ := h.closing_lf
  rw [h.closing.line,eq,TriviaAudit.append,show containsLT [10] = true by rfl,Bool.or_true]

end Ecma262.Runtime.DynamicEarlyAudit.Cuts.Boundaries

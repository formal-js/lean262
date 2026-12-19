module

public import Ecma262.Runtime.DynamicEarlyAuditBody
public import Ecma262.Runtime.DynamicEarlyAuditOpening

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {text : JSString} {pm bm marks : List Bool}
    {shape : RawShape c k out xs} {s : DynamicSource k params text}

/-- The characters following the unmodified joined parameter text. -/
def separator (source : DynamicSource k params text) : Source :=
  10 :: 41 :: 32 :: 123 :: (stringToCodePoints source.bodyParse ++ [125])

def Position (a : RawShape c k out xs) (source : DynamicSource k params text)
    (bits : List Bool) : Prop :=
  rawTokens (written bits a.params) ++ a.right.leading = stringToCodePoints source.joined ++ [10]

def AfterHead (a : RawShape c k out xs) (source : DynamicSource k params text)
    (pbits bbits : List Bool) : Prop :=
  ∃ gs, Lexed c k.expressionGoal [] a.paramFront false [] gs (Head.rest source)
    (written pbits a.params ++ a.right :: a.openBrace ::
      (written bbits a.body ++ [a.closeBrace]))
    (pbits ++ false :: false :: (bbits ++ [false]))

theorem right_lf (pos : Position shape s pm) (lex : AfterHead shape s pm bm) :
    ∃ leading, shape.right.leading = leading ++ [10] ∧
      stringToCodePoints s.joined = rawTokens (written pm shape.params) ++ leading := by
  obtain ⟨_,scan⟩ := lex
  have no := Cuts.raw_noLF (part := written pm shape.params) scan.scan
    (fun _ e => List.mem_append_left _ e)
  unfold Position at pos
  have last := congrArg List.getLast? pos
  rw [List.getLast?_append,List.getLast?_append] at last
  cases eq : shape.right.leading.getLast? with
  | none => rw [eq] at last; exact (no last).elim
  | some p =>
    rw [eq] at last
    obtain ⟨leading,lead⟩ := List.getLast?_eq_some_iff.mp (eq.trans last :
      shape.right.leading.getLast? = some 10)
    rw [lead,←List.append_assoc] at pos
    exact ⟨leading,lead,(List.append_cancel_right pos).symm⟩

theorem parameter_scan (pos : Position shape s pm) (lex : AfterHead shape s pm bm)
    (mask : Cuts.Mask shape.params pm)
    (ends : LexBoundary.Ends c (stringToCodePoints s.joined) (separator s)) :
    ∃ gs, Lexed c .FormalParameters k.parameterFlags [] false [] gs
      (stringToCodePoints s.joined) (written pm shape.params) pm := by
  obtain ⟨leading,eq,layout⟩ := right_lf pos lex
  obtain ⟨gs,scan⟩ := lex
  have e : Head.rest s = stringToCodePoints s.joined ++ separator s := by
    simp [Head.rest,separator]
  rw [e] at scan
  refine LexBoundary.project_lex (gs := gs) (w := shape.right) (pre := [])
    (more := shape.openBrace :: (written bm shape.body ++ [shape.closeBrace]))
    (ms := false :: (bm ++ [false])) (trailing := leading)
    shape.param_context (LexBoundary.safe_lf _) ends mask rfl layout ⟨[10],eq.symm⟩ ?_
  rw [List.append_nil]
  exact scan

end Ecma262.Runtime.DynamicEarlyAudit

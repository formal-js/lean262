module

public import Ecma262.Runtime.DynamicEarlyAuditCutsLexed
public import Ecma262.Runtime.DynamicEarlyAuditCutsEnd
public import Ecma262.Runtime.DynamicEarlyAuditContext

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode ASI UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {body : JSString} {pm bm : List Bool}

namespace Cuts

theorem At.after (h : At c g args before ins t ts ms) :
    ∃ gs, Lexed c g args (before ++ [t]) false [] gs (rawTokens ts) ts ms := by
  obtain ⟨_,_,gs,_,_,later⟩ := h.scans
  exact ⟨gs,later⟩

theorem At.token (h : At c g args before ins t ts ms) {p : CodePoint}
    (word : t.text.map Fin.val = [p.val]) :
    t = ⟨[p],containsLT t.leading,t.leading⟩ := by
  obtain ⟨text,line,leading⟩ := t
  have flag := h.line
  simp only at word flag ⊢
  cases text with
  | nil => contradiction
  | cons q text =>
    obtain ⟨eq,empty⟩ := List.cons.inj word
    obtain rfl := Fin.ext eq
    obtain rfl := List.map_eq_nil_iff.mp empty
    rw [flag]

/-- Scanner states at all delimiters following the header. Insertion
bits can occur on either fragment's last augmented token. The opening
brace, immediately preceded by the copied right parenthesis in the
augmented stream, has no insertion. -/
structure Boundaries (shape : RawShape c k out xs) (s : DynamicSource k params body)
    (pm bm : List Bool) : Prop where
  source : Head.rest s = rawTokens (written pm shape.params ++ shape.right :: shape.openBrace ::
    (written bm shape.body ++ [shape.closeBrace]))
  right : At c k.expressionGoal [] (shape.paramFront ++ shape.params)
    (inserted pm) shape.right (shape.openBrace :: (written bm shape.body ++ [shape.closeBrace]))
    (false :: (bm ++ [false]))
  opening : At c k.expressionGoal [] (shape.paramFront ++ shape.params ++ [shape.right])
    false shape.openBrace (written bm shape.body ++ [shape.closeBrace]) (bm ++ [false])
  closing : At c k.expressionGoal [] (shape.bodyFront ++ shape.body)
    (inserted bm) shape.closeBrace [] []

namespace Boundaries
variable {shape : RawShape c k out xs} {s : DynamicSource k params body}
    (h : Boundaries shape s pm bm)
include h

theorem before_body :
    ∃ gs, Lexed c k.expressionGoal [] shape.bodyFront false [] gs
      (rawTokens (written bm shape.body ++ [shape.closeBrace]))
      (written bm shape.body ++ [shape.closeBrace]) (bm ++ [false]) := by
  simpa only [RawShape.bodyFront,List.append_assoc,List.cons_append,List.nil_append] using
    h.opening.after

theorem right_token : shape.right = ⟨[41],containsLT shape.right.leading,shape.right.leading⟩ :=
  h.right.token (p := 41) shape.rightWord

theorem opening_token :
    shape.openBrace = ⟨[123],containsLT shape.openBrace.leading,shape.openBrace.leading⟩ :=
  h.opening.token (p := 123) shape.openWord

theorem closing_token :
    shape.closeBrace = ⟨[125],containsLT shape.closeBrace.leading,shape.closeBrace.leading⟩ :=
  h.closing.token (p := 125) shape.closeWord

/-- Exact split of the decoded source at the three observed delimiters.
The leading trivia of each token is kept independent of the fragment
strings. In particular this result does not assume alignment. -/
theorem split :
    Head.rest s =
      rawTokens (written pm shape.params) ++ shape.right.leading ++ [41] ++
      shape.openBrace.leading ++ [123] ++ rawTokens (written bm shape.body) ++
      shape.closeBrace.leading ++ [125] := by
  have a : shape.right.text = [41] := congrArg Token.text h.right_token
  have b : shape.openBrace.text = [123] := congrArg Token.text h.opening_token
  have e : shape.closeBrace.text = [125] := congrArg Token.text h.closing_token
  simp only [h.source,rawTokens,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,a,b,e]

theorem barrier :
    stringToCodePoints s.joined ++ [10,41,32,123] ++ stringToCodePoints s.bodyParse =
      rawTokens (written pm shape.params) ++ shape.right.leading ++ [41] ++
      shape.openBrace.leading ++ [123] ++ rawTokens (written bm shape.body) ++
      shape.closeBrace.leading := List.append_cancel_right h.split

end Boundaries
end Cuts

open Cuts in
theorem RawShape.cuts (shape : RawShape c k out xs) (s : DynamicSource k params body)
    (canonical : shape.before.flatMap Node.span = Head.tokens k)
    (later : Lexed c k.expressionGoal [] (Head.tokens k) false [] tail (Head.rest s)
      (written pm shape.params ++ shape.right :: shape.openBrace ::
        (written bm shape.body ++ [shape.closeBrace]))
      (pm ++ false :: false :: (bm ++ [false])))
    (paramsMask : Mask shape.params pm) (bodyMask : Mask shape.body bm) :
    Boundaries shape s pm bm := by
  have eq := exact_source s later
  have pre : shape.paramFront = Head.tokens k := canonical
  rw [←pre] at later
  have right := at_token later paramsMask eq
  obtain ⟨_,start⟩ := right.after
  have opening := at_token (pre := []) (pm := []) (t := shape.openBrace)
    (ts := written bm shape.body ++ [shape.closeBrace]) start .nil rfl
  rw [List.append_nil] at opening
  obtain ⟨_,resume⟩ := opening.after
  have pos : shape.paramFront ++ shape.params ++ [shape.right] ++ [shape.openBrace] =
      shape.bodyFront := by simp [RawShape.bodyFront]
  rw [pos] at resume
  exact ⟨eq,right,opening,at_token resume bodyMask rfl⟩

end Ecma262.Runtime.DynamicEarlyAudit

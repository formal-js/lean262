module

public import Ecma262.Runtime.DynamicEarlyAuditPosition
public import Ecma262.Runtime.DynamicEarlyAuditJoined

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {k : DynamicKind} {out original : Grammar.Stream}
    {params : List JSString} {text : JSString} {pm bm marks : List Bool}
    {s : DynamicSource k params text} {d : Parse c k.expressionGoal [] out}

/-- Every parse of an assembled dynamic function supplies this evidence
without using the standalone parameter or body parses. -/
structure Assembly (d : Parse c k.expressionGoal [] out) (source : DynamicSource k params text)
    (original : Grammar.Stream) (marks pm bm : List Bool) : Prop where
  steps : Steps c k.expressionGoal [] [] original out marks (roles .other d)
  masks : marks = List.replicate (rawShape d).paramFront.length false ++
    (pm ++ false :: false :: (bm ++ [false]))
  params : Cuts.Mask (rawShape d).params pm
  body : Cuts.Mask (rawShape d).body bm
  remaining : AfterHead (rawShape d) source pm bm
  cuts : Cuts.Boundaries (rawShape d) source pm bm

theorem assembly (d : Parse c k.expressionGoal [] out)
    (lex : Lexed c k.expressionGoal [] [] (k.expressionGoal == .Script || k.expressionGoal == .Module)
      [] gs (stringToCodePoints s.full) original marks)
    (steps : Steps c k.expressionGoal [] [] original out marks (roles .other d)) :
    ∃ pm bm, Assembly d s original marks pm bm := by
  rw [show (k.expressionGoal == NT.Script || k.expressionGoal == NT.Module) = false from
    by cases k <;> rfl] at lex
  obtain ⟨canonical,pm,bm,gs,hp,_,mask,more⟩ := (rawShape d).header s lex steps
  obtain ⟨p,b⟩ := Cuts.masks (shape := rawShape d) steps hp mask
  exact ⟨pm,bm,steps,mask,p,b,⟨gs,by unfold RawShape.paramFront; rw [canonical]; exact more⟩,
    (rawShape d).cuts s canonical more p b⟩

namespace Assembly
variable (a : Assembly d s original marks pm bm)
include a

theorem observed (refined : FullyRefines c (root d) expr) :
    ∃ p b, operands (restoreSpans marks expr) = some (p,b) ∧
      RefinedText c k.bodyGoal k.bodyFlags ((rawShape d).observedBody bm) b := by
  rw [rawRoot d] at refined
  obtain ⟨_,_,_,rb,eq⟩ := (rawShape d).expression marks refined
  have win := (rawShape d).body_window a.cuts a.params.length a.body.length a.masks a.steps
  exact ⟨_,_,eq,win.reparse (by cases k <;> rfl) (by cases k <;> rfl) (rawShape d).code
    (.inr (rawShape d).closeWord) rb⟩

theorem both (pos : Position (rawShape d) s pm)
    (ends : LexBoundary.Ends c (stringToCodePoints s.joined) (separator s)) :
    Windows (rawShape d) s marks := by
  have w := (rawShape d).body_window a.cuts a.params.length a.body.length a.masks a.steps
  rw [a.cuts.observed_body pos] at w
  refine ⟨?_,w⟩
  have steps := a.steps
  rw [(rawShape d).original_eq a.params.length a.masks steps,a.masks] at steps
  obtain ⟨p,ps⟩ := ((rawShape d).semicolons a.params.length a.body.length steps).1
  obtain ⟨_,lex⟩ := parameter_scan pos a.remaining a.params ends
  unfold Window
  rw [((rawShape d).take_masks a.params.length a.body.length a.masks).1]
  exact ⟨_,_,lex,p,ps⟩

end Assembly
end Ecma262.Runtime.DynamicEarlyAudit

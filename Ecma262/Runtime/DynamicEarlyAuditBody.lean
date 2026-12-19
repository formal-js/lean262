module

public import Ecma262.Runtime.DynamicEarlyAuditCutsLF
public import Ecma262.Runtime.DynamicEarlyAuditSteps
public import Ecma262.Runtime.DynamicEarlyAuditEnds

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {k : DynamicKind} {xs : List Node} {out : Grammar.Stream}
    {params : List JSString} {text : JSString} {pm bm marks : List Bool}
    {shape : RawShape c k out xs} {s : DynamicSource k params text}

namespace RawShape

def observedBody (a : RawShape c k out xs) (bits : List Bool) :=
  rawTokens (written bits a.body) ++ a.closeBrace.leading

theorem take_masks (a : RawShape c k out xs)
    (hp : pm.length = a.params.length) (hb : bm.length = a.body.length)
    (eq : marks = List.replicate a.paramFront.length false ++
      (pm ++ false :: false :: (bm ++ [false]))) :
    (a.paramTail marks).take a.params.length = pm ∧
    (a.bodyTail marks).take a.body.length = bm := by
  have e : a.paramTail marks = pm ++ false :: false :: (bm ++ [false]) := by
    rw [paramTail,eq]
    exact List.drop_left' (by simp [paramFront])
  rw [bodyTail,e,←hp,←hb,List.take_left,List.drop_left]
  exact ⟨rfl,List.take_left⟩

end RawShape

namespace Cuts.Boundaries

theorem body_scan (cuts : Boundaries shape s pm bm)
    (mask : Mask shape.body bm) :
    ∃ gs, Lexed c k.bodyGoal k.bodyFlags [] false [] gs
      (shape.observedBody bm) (written bm shape.body) bm := by
  obtain ⟨gs,lex⟩ := cuts.before_body
  have word : shape.closeBrace.text = [125] := congrArg Token.text cuts.closing_token
  have ends : LexBoundary.Ends c (shape.observedBody bm) [125] := by
    obtain ⟨pref,e⟩ := cuts.closing_lf
    rw [RawShape.observedBody,e,←List.append_assoc]
    exact LexBoundary.Ends.body c _
  have eq : rawTokens (written bm shape.body ++ [shape.closeBrace]) =
      shape.observedBody bm ++ [125] := by simp [RawShape.observedBody,rawTokens,word]
  rw [eq] at lex
  refine LexBoundary.project_lex (gs := gs) (w := shape.closeBrace) (pre := []) (ms := []) (more := [])
    shape.body_context (LexBoundary.safe_brace []) ends mask rfl rfl (List.prefix_refl _) ?_
  rw [List.append_nil]
  exact lex

end Cuts.Boundaries

/-- Standalone lexical/ASI derivations suffice to obtain an independent
refined parse of a nested operand. No successful standalone parse of
that text is assumed. -/
theorem Window.reparse (win : Window c nt args src tokens mask)
    (syn : LexicalAudit.syntactic nt = true)
    (internal : SourceAgreement.Localization.Reachable.external nt = false)
    (lic : SourceAgreement.Localization.Licensed c nt (fragmentEnv c args)
      tokens (t :: suffix) children)
    (close : Delimiter.Closing t)
    (nested : FullyRefines c (.production nt tokens (fragmentEnv c args) children) x) :
    RefinedText c nt args src (restoreSpans mask x) := by
  obtain ⟨_,_,lex,p,steps⟩ := win
  obtain ⟨q,eq⟩ := Delimiter.standalone syn lic close
  rw [fragmentEnv,←eq,SourceAgreement.Internal.roots SourceAgreement.fixed syn internal q p] at nested
  have restore : restoreSpans mask x = restoreSpans (mask.take tokens.length) x := by
    apply DynamicEarlyAuditMask.same_window ((SourceAgreement.spanned_root p).refines nested.refines)
    rw [←nested.refines.span,root_span,List.take_take,Nat.min_self]
  rw [restore]
  exact .parsed lex p steps nested

namespace RawShape
variable {d : Parse c k.expressionGoal [] out} (a : RawShape c k out (root d).children)

theorem original_eq (hp : pm.length = a.params.length)
    (eq : marks = List.replicate a.paramFront.length false ++
      (pm ++ false :: false :: (bm ++ [false])))
    (steps : Steps c k.expressionGoal [] [] original out marks (roles .other d)) :
    original = a.paramFront ++ (written pm a.params ++
      a.right :: a.openBrace :: (written bm a.body ++ [a.closeBrace])) := by
  obtain ⟨pbits,bbits,plen,_,full,src⟩ := a.windows steps
  have two := List.append_cancel_left (full.symm.trans eq)
  have first := congrArg (List.take a.params.length) two
  rw [List.take_left' plen,List.take_left' hp] at first
  subst pbits
  have beq := List.append_cancel_right (List.cons.inj (List.cons.inj (List.append_cancel_left two)).2).2
  subst bbits
  exact src

theorem body_window (cuts : Cuts.Boundaries a s pm bm) (hp : pm.length = a.params.length)
    (hb : bm.length = a.body.length)
    (eq : marks = List.replicate a.paramFront.length false ++
      (pm ++ false :: false :: (bm ++ [false])))
    (steps : Steps c k.expressionGoal [] [] original out marks (roles .other d)) :
    Window c k.bodyGoal k.bodyFlags (a.observedBody bm) a.body (a.bodyTail marks) := by
  have masks := Cuts.masks (shape := a) steps hp eq
  obtain ⟨_,lex⟩ := cuts.body_scan masks.2
  rw [a.original_eq hp eq steps,eq] at steps
  obtain ⟨b,body⟩ := (a.semicolons hp hb steps).2
  unfold Window
  rw [(a.take_masks hp hb eq).2,show (k.bodyGoal == NT.Script || k.bodyGoal == NT.Module) = false
    from by cases k <;> rfl]
  exact ⟨_,_,lex,b,body⟩

end RawShape
end Ecma262.Runtime.DynamicEarlyAudit

module

public import Ecma262.Runtime.DynamicEarlyAuditMirror

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode UTF16 LexicalDeterminism Chart.Failure
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k : DynamicKind} {out original : Grammar.Stream}
    {params : List JSString} {text : JSString} {pm bm marks : List Bool}
    {s : DynamicSource k params text} {d : Parse c k.expressionGoal [] out}

theorem Assembly.parameters (a : Assembly d s original marks pm bm)
    (parse : RefinedText c .FormalParameters k.parameterFlags (stringToCodePoints s.joined) p) :
    Position (rawShape d) s pm ∧
    Window c .FormalParameters k.parameterFlags (stringToCodePoints s.joined)
      (rawShape d).params ((rawShape d).paramTail marks) := by
  obtain ⟨_,scan⟩ := a.remaining
  have eq : Head.rest s = stringToCodePoints s.joined ++ separator s := by
    simp [Head.rest,separator]
  rw [eq,←List.append_nil (rawShape d).paramFront] at scan
  unfold separator at scan
  have steps := a.steps
  rw [(rawShape d).original_eq a.params.length a.masks steps,a.masks] at steps
  obtain ⟨u,h⟩ := ((rawShape d).semicolons a.params.length a.body.length steps).1
  have frame : Compare.Frame c k.parameterFlags (rawShape d).params []
      (written pm (rawShape d).params) pm :=
    ⟨⟨_,_,h,full_paths rfl u,⟨u⟩⟩,_,rfl,a.params,rfl⟩
  cases parse with
  | parsed standalone q sub _ =>
    obtain ⟨tokens,bits,layout⟩ := Compare.follow (rawShape d).paramsSlice (rawShape d).rightWord
      standalone ⟨[],_,_,_,sub,⟨q⟩⟩ ⟨_,_,sub,full_paths rfl q,⟨q⟩⟩ frame scan
    refine ⟨layout,?_⟩
    unfold Window
    rw [((rawShape d).take_masks a.params.length a.body.length a.masks).1]
    rw [←tokens,←bits] at standalone
    exact ⟨_,_,standalone,u,h⟩

/-- CreateDynamicFunction performs three independent parses. For every
constructor kind and both grammar configurations, the third parse has
exactly the two stored trees as operands, including the original trivia,
supplemental derivations' trees, ASI-restored spans and argument flags. -/
theorem three_parses
    (params : RefinedText c .FormalParameters k.parameterFlags (stringToCodePoints s.joined) p)
    (body : RefinedText c k.bodyGoal k.bodyFlags (stringToCodePoints s.bodyParse) b)
    (expression : RefinedText c k.expressionGoal [] (stringToCodePoints s.full) e) :
    operands e = some (p,b) := by
  cases expression with
  | parsed lex d steps refined =>
    obtain ⟨_,_,a⟩ := assembly (s := s) d lex steps
    obtain ⟨pos,first⟩ := a.parameters params
    have second := (rawShape d).body_window a.cuts a.params.length a.body.length a.masks steps
    rw [a.cuts.observed_body pos] at second
    exact operands_of_windows d refined ⟨first,second⟩ params body

theorem aligned_accepted (h : DynamicAccepted f s p b e) : operands e = some (p,b) :=
  three_parses h.parameterParse h.bodyParse h.expressionParse

theorem aligned_of_success (ok : analyze f s budget = .ok t) : aligned t = true :=
  (aligned_iff t).mpr (aligned_accepted (accepted ok))

theorem stored_checks (h : DynamicAccepted f s p b e) :
    Restrictions k p b ∧ checkTree (dynamicConfig f b) f p = .ok () := by
  have parts := aligned_accepted h
  obtain ⟨a,c,actual,checks⟩ := composed h
  rw [parts] at actual
  cases actual
  exact ⟨checks,AnnexC.parameterCheck h (parameter_site h parts)⟩

end Ecma262.Runtime.DynamicEarlyAudit

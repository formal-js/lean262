module

public import Ecma262.Runtime.StatementAudit.SwitchClauses
public import Ecma262.Runtime.StatementAudit.SwitchJumps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar LoopAudit ScriptSyntax SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y : Node} {s : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path : List Nat} {k : NT}

private def Built (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (node : Node) :=
  ∃ ps cases, compile r opts node path cfg false =
    .ok (.caseBlock (ScriptBody.list ps) cases) ∧ Good (scopes node) ps

private theorem join (valid : accepted r opts cfg (.production .CaseBlock ts ρ xs) = .ok ())
    (script : cfg.moduleGoal = false) (input : Inputs r opts cfg path 0 xs ps)
    (a : Cases) (d : Option ScriptBody) (b : Cases)
    (step : switchPart (web r cfg) .CaseBlock ps = switchBlock (web r cfg) a d b)
    (names : Good (scopes (.production .CaseBlock ts ρ xs)) (allParts a d b)) :
    Built r opts cfg path (.production .CaseBlock ts ρ xs) := by
  obtain ⟨cases,done⟩ := block (caseValid valid script) names
  exact ⟨_,cases,(caseCompiled valid script input).trans (step.trans done),names⟩

private theorem assembleBlock (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Children r opts n s)
    (visit : Visit r n s path (.production .CaseBlock ts ρ xs))
    (off : ρ .Return = false) :
    Built r opts (config r (base r) n) path (.production .CaseBlock ts ρ xs) := by
  have valid := visit.checked (by decide) ok
  obtain ⟨row,m,h⟩ := visit.row (by decide)
  change row ∈ [_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · cases h with | word h =>
    cases h with | word h =>
    cases h
    apply join valid rfl (.word (.word .done)) [] none [] rfl
    exact ⟨⟨.same {},rfl,rfl,rfl⟩,by simp [Clean,allParts]⟩
  · cases h with | word h =>
    cases h with | call first h =>
    cases h with | word h =>
    cases h
    obtain ⟨cs,a,l⟩ := clauses ok ready first off
    apply join valid rfl (.word (.call a (.word .done))) cs none [] rfl
    simp only [allParts,List.map_nil,Option.toList_none,List.append_nil]
    exact l.normal
  · cases h with | word h =>
    cases h with | call middle h =>
    cases h with | word h =>
    cases h
    obtain ⟨p,d,m⟩ := fallback ok ready middle off
    exact join valid rfl (.word (.call d (.word .done))) [] (some p) [] rfl m.normal
  · cases h with | word h =>
    cases h with | call middle h =>
    cases h with | call last h =>
    cases h with | word h =>
    cases h
    obtain ⟨p,d,m⟩ := fallback ok ready middle off
    obtain ⟨cs,b,u⟩ := clauses ok ready last off
    exact join valid rfl (.word (.call d (.call b (.word .done)))) [] (some p) cs rfl
      (m.append u).normal
  · cases h with | word h =>
    cases h with | call first h =>
    cases h with | call middle h =>
    cases h with | word h =>
    cases h
    obtain ⟨cs,a,l⟩ := clauses ok ready first off
    obtain ⟨p,d,m⟩ := fallback ok ready middle off
    apply join valid rfl (.word (.call a (.call d (.word .done)))) cs (some p) [] rfl
    simp only [allParts,List.map_nil,List.append_nil]
    exact (l.append m).normal
  · cases h with | word h =>
    cases h with | call first h =>
    cases h with | call middle h =>
    cases h with | call last h =>
    cases h with | word h =>
    cases h
    obtain ⟨cs,a,l⟩ := clauses ok ready first off
    obtain ⟨p,d,m⟩ := fallback ok ready middle off
    obtain ⟨ds,b,u⟩ := clauses ok ready last off
    exact join valid rfl (.word (.call a (.call d (.call b (.word .done)))))
      cs (some p) ds rfl ((l.append m).append u).normal

/-- The compiler evaluates the discriminant before entering the shared
lexical scope. The entire switch consumes free breaks and propagates
only its var-scoped names and any free continues. -/
def result (r : Realm) (cfg : Config) (test : Syntax.Expr) (ps : List ScriptBody)
    (cases : IR.Cases) : ScriptBody :=
  let combined := ScriptBody.list ps
  {code := .switch test.code (blockDecls combined) cases (web r cfg),
   variables := blockVars combined,freeContinue := combined.freeContinue}

theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .SwitchStatement) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  subst k
  have children := ready rfl
  have valid := req.checked ok (by decide)
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  obtain ⟨off,_,m,h⟩ := top req leaf
  cases List.mem_singleton.mp m
  cases h with | word h =>
  cases h with | word h =>
  cases h with | call expr h =>
  cases h with | word h =>
  cases h with | call body h =>
  cases h
  obtain ⟨test,good⟩ := children.expr expr
  obtain ⟨ps,cases,done,names⟩ := assembleBlock ok children body off
  obtain ⟨sc,scope,_,vars⟩ := names.1
  refine req.of_vars (by decide) (vs := sc.normal.variables) ?_
    (result r (config r (base r) n) test ps cases) ?_ vars rfl rfl names.flags.1 rfl
  · rw [leaf]
    unfold namesOnly
    change (do return Scopes.same {variables := (← scopes _).normal.variables} :
      Declarations.Result) = _
    rw [scope]; rfl
  · rw [leaf] at valid ⊢
    rw [compiled (by decide) valid (.word (.word (.call good (.word (.call done .done)))))
      (.inl ⟨_,_,rfl⟩)]
    rfl

theorem local_of_reduced (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (ready : ReducedReady r opts n s) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req rfl (ready_of_reduced ok req ready)

end Ecma262.Runtime.StatementAudit.Switch

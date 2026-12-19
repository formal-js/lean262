module

public import Ecma262.Runtime.StatementAudit.SwitchCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar LoopAudit ScriptSyntax SourceCode Declarations SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y : Node} {s : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path : List Nat}

private theorem noUsing
    (valid : accepted r opts cfg (.production k ts ρ xs) = .ok ())
    (kind : k = .CaseClause ∨ k = .DefaultClause)
    (direct : StatementErrors.direct (.production k ts ρ xs) .StatementList = some x) :
    StatementErrors.containsUsing x = false := by
  rcases kind with rfl|rfl <;>
    simp only [accepted,validStatementNode,Node.symbol,direct,Option.any_some] at valid
  all_goals
    split at valid
    · cases valid
    · exact Bool.eq_false_iff.mpr (by assumption)

theorem clause (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Children r opts n s)
    (visit : Visit r n s path (.production .CaseClause ts ρ xs))
    (off : ρ .Return = false) :
    ∃ test p, compile r opts (.production .CaseClause ts ρ xs) path (config r (base r) n) false =
      .ok (.cases [(test,p)]) ∧ Good (scopes (.production .CaseClause ts ρ xs)) [p] := by
  have valid := visit.checked (by decide) ok
  obtain ⟨row,m,h⟩ := visit.row (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word h =>
    cases h with | call expr h =>
    cases h with | word h =>
    cases h
    obtain ⟨e,done⟩ := ready.expr expr
    rw [compiled (by decide) valid (.word (.call done (.word .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,Good.empty⟩
  · cases h with | word h =>
    cases h with | call expr h =>
    cases h with | word h =>
    cases h with | call stmt h =>
    cases h
    obtain ⟨e,done⟩ := ready.expr expr
    obtain ⟨ps,code,names⟩ := list ready stmt off (noUsing valid (.inl rfl) rfl)
    rw [compiled (by decide) valid (.word (.call done (.word (.call code .done)))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,names.group⟩

theorem fallback (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Children r opts n s)
    (visit : Visit r n s path (.production .DefaultClause ts ρ xs))
    (off : ρ .Return = false) :
    ∃ p, compile r opts (.production .DefaultClause ts ρ xs) path (config r (base r) n) false =
      .ok (.defaultClause p) ∧ Good (scopes (.production .DefaultClause ts ρ xs)) [p] := by
  have valid := visit.checked (by decide) ok
  obtain ⟨row,m,h⟩ := visit.row (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word h =>
    cases h with | word h =>
    cases h
    rw [compiled (path := path) (by decide) valid (.word (.word .done)) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,Good.empty⟩
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | call stmt h =>
    cases h
    obtain ⟨ps,code,names⟩ := list ready stmt off (noUsing valid (.inr rfl) rfl)
    rw [compiled (by decide) valid (.word (.word (.call code .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names.group⟩

theorem clauses {path : List Nat} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Children r opts n s)
    (visit : Visit r n s path (.production .CaseClauses ts ρ xs))
    (off : ρ .Return = false) :
    ∃ cs, compile r opts (.production .CaseClauses ts ρ xs) path (config r (base r) n) false =
      .ok (.cases cs) ∧ Good (scopes (.production .CaseClauses ts ρ xs)) (cs.map Prod.snd) := by
  have valid := visit.checked (by decide) ok
  obtain ⟨row,m,h⟩ := visit.row (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call inner h =>
    cases h
    obtain ⟨_,_,code,names⟩ := clause ok ready inner off
    rw [compiled (by decide) valid (.call code .done) (.inr ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names⟩
  · cases h with | call prior h =>
    cases h with | call last h =>
    cases h
    obtain ⟨cs,first,a⟩ := clauses ok ready prior off
    obtain ⟨e,p,code,b⟩ := clause ok ready last off
    rw [compiled (by decide) valid (.call first (.call code .done)) (.inr ⟨_,_,rfl⟩)]
    refine ⟨cs ++ [(e,p)],rfl,?_⟩
    rw [List.map_append]
    exact a.append b
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.StatementAudit.Switch

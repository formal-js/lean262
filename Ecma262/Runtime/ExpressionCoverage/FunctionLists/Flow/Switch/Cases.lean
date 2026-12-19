module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Inputs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

theorem ordinary (h : StaticSeries.declaration x = true) : StatementErrors.containsUsing x = false := by
  unfold StaticSeries.declaration at h
  split at h
  · rfl
  · change ((StatementErrors.containsUsing _ || false) || false) = false
    simpa using h
  · contradiction

theorem cleanItem (h : item offer x = true) : StatementErrors.containsUsing x = false := by
  unfold item at h
  split at h
  · rfl
  · rcases Bool.or_eq_true_iff.mp h with old|extra
    · exact ordinary old
    · simpa using (Bool.and_eq_true_iff.mp extra).2
  · contradiction

theorem cleanList {x : Node} (h : rows offer x = true) : StatementErrors.containsUsing x = false := by
  rw [rows.eq_def] at h
  split at h
  · change (StatementErrors.containsUsing _ || false) = false
    rw [cleanItem h];rfl
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    change (StatementErrors.containsUsing _ || (StatementErrors.containsUsing _ || false)) = false
    rw [cleanList a,cleanItem b];rfl
  · contradiction
termination_by sizeOf x
decreasing_by subst_vars; simp; omega

private theorem clear (kind : k = .CaseClause ∨ k = .DefaultClause)
    (direct : StatementErrors.direct (.production k ts ρ xs) .StatementList = some y)
    (h : rows offer y = true) : accepted r opts cfg (.production k ts ρ xs) = .ok () := by
  rcases kind with rfl|rfl <;>
    simp only [accepted,validStatementNode,Node.symbol,direct,Option.any_some,cleanList h] <;> rfl

theorem clause (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (ih : Supply (Nested ctx root allow) x)
    (test : caseTest offer x = true) (path : List Nat) (tail : Bool) :
    ∃ e p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.cases [(e,p)]) ∧
      Agrees allow (scopes x) [p] := by
  unfold caseTest at test
  split at test
  · obtain ⟨_,done⟩ := Jumps.expression site.supply (site.here.child (.tail _ (.head _)))
      (down site (by decide) (.tail _ (.head _))).valid (1::path) false
    rw [compiled (tail := tail) (by decide) rfl (.word (.skip rfl done (.word .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,Agrees.empty⟩
  · obtain ⟨_,done⟩ := Jumps.expression site.supply (site.here.child (.tail _ (.head _)))
      (down site (by decide) (.tail _ (.head _))).valid (1::path) false
    obtain ⟨_,code,names⟩ := sequenceCode (down site (by decide) (.tail _ (.tail _ (.tail _ (.head _))))) checked added test
      (ih.down rfl (.tail _ (.tail _ (.tail _ (.head _))))) (3::path) tail
    rw [compiled (tail := tail) (by decide) (clear (.inl rfl) rfl test) (.word (.skip rfl done (.word (.pass rfl code .done)))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,_,rfl,names.group⟩
  · contradiction

theorem fallback (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (ih : Supply (Nested ctx root allow) x)
    (test : defaultTest offer x = true) (path : List Nat) (tail : Bool) :
    ∃ p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.defaultClause p) ∧
      Agrees allow (scopes x) [p] := by
  unfold defaultTest at test
  split at test
  · rw [compiled (tail := tail) (path := path) (by decide) rfl (.word (.word .done)) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,Agrees.empty⟩
  · obtain ⟨_,code,names⟩ := sequenceCode (down site (by decide) (.tail _ (.tail _ (.head _)))) checked added test
      (ih.down rfl (.tail _ (.tail _ (.head _)))) (2::path) tail
    rw [compiled (tail := tail) (by decide) (clear (.inr rfl) rfl test) (.word (.word (.pass rfl code .done))) (.inl ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names.group⟩
  · contradiction

theorem clauses {x : Node} (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (ih : Supply (Nested ctx root allow) x)
    (test : clausesTest offer x = true) (path : List Nat) (tail : Bool) :
    ∃ cs, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.cases cs) ∧
      Agrees allow (scopes x) (cs.map Prod.snd) := by
  rw [clausesTest.eq_def] at test
  split at test
  · obtain ⟨_,_,code,names⟩ := clause (down site (by decide) (.head _)) checked added
      (ih.down rfl (.head _)) test (0::path) tail
    rw [compiled (tail := tail) (by decide) rfl (.pass rfl code .done) (.inr ⟨_,_,rfl⟩)]
    exact ⟨_,rfl,names⟩
  · obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨cs,first,a⟩ := clauses (down site (by decide) (.head _)) checked added
      (ih.down rfl (.head _)) prior (0::path) tail
    obtain ⟨e,p,code,b⟩ := clause (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) last (1::path) tail
    rw [compiled (tail := tail) (by decide) rfl (.pass rfl first (.pass rfl code .done)) (.inr ⟨_,_,rfl⟩)]
    refine ⟨cs ++ [(e,p)],rfl,?_⟩
    rw [List.map_append]
    exact a.append b
  · contradiction
termination_by sizeOf x
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch

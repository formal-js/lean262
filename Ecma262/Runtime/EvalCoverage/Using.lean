module

public import Ecma262.Runtime.ExpressionCoverage.Total.Scripts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax LoopAudit
open ExpressionCoverage ExpressionCoverage.FunctionLists
open StatementErrors (containsUsing)
open StatementAudit (tree)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node}
  {x y : Node} {d : Option EvalContext} {src : Source} {f : Features}
  {ps : List ScriptBody}

/-- The ScriptBody checks apply both to direct and indirect eval.
Use the strictness at its actual source occurrence. -/
private theorem bodyChecks (ok : Accepted (.eval d) f src (tree ts us ρ σ x))
    (kind : x.symbol = some .StatementList) :
    Labels.inspect .nesting x {} = false ∧ containsUsing x = false := by
  have checked := ((sequence_ok _ _).mp ok.errors).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have stmts := checked.2.1
  unfold validStatements at stmts
  simp only [stable,complete,ite_true] at stmts
  have pos : occurrence (tree ts us ρ σ x) [0] = some (.production .ScriptBody us σ [x]) := rfl
  obtain ⟨_,mode⟩ := Classes.mode_at pos (Flow.outer (.eval d) f (tree ts us ρ σ x)) false
  obtain ⟨localOk,labels⟩ := (sequence_ok _ _).mp (checked_at stmts pos mode)
  constructor
  · simp only [Node.symbol] at labels
    split at labels
    · rename_i valid
      exact (Bool.or_eq_false_iff.mp (Total.noJump valid)).1
    · split at labels <;> contradiction
  · have direct : StatementErrors.direct (.production .ScriptBody us σ [x]) .StatementList = some x := by
      simp [StatementErrors.direct,Node.children,kind]
    simp only [validStatementNode,Node.symbol,direct,Option.any_some] at localOk
    split at localOk
    · contradiction
    · exact Bool.eq_false_iff.mpr (by assumption)

private structure Inputs (ctx : Context) (x : Node) : Prop where
  site : Nested.Site ctx x
  supply : Directive.Supply ctx x
  valid : Valid ctx x
  safe : Labels.inspect .nesting x {} = false
  clear : containsUsing x = false

private theorem Inputs.sub (h : Inputs ctx (.production .StatementList ts ρ xs))
    (mem : x ∈ xs) (safe : Labels.inspect .nesting x {} = false)
    (clear : containsUsing x = false) : Inputs ctx x := by
  have loc := (Within.self (.production .StatementList ts ρ xs)).child mem
  exact ⟨h.site.down loc.position,Nested.supply_down h.supply loc.position,
    h.valid.child mem (fun _ => by cases ctx.cfg.strict <;> cases x <;> rfl),safe,clear⟩

private def Clean (ctx : Context) (x : Node) (path : List Nat) : Prop :=
  ∃ p : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg false = .ok (.body p) ∧
    p.usingDecl = false

/-- A labelled function, ordinary function declaration or class
declaration adds its binding, with no current-scope disposable resource. -/
private theorem special (h : Inputs ctx x) (extra : Nested.special x = true)
    (path : List Nat) : Clean ctx x path := by
  have all := Total.specialChildren h.site (Total.allItems Total.cleared h.site) extra
  have ih : Nested.Induction x :=
    fun _ _ _ supply site valid yes => Nested.item supply site valid yes
  obtain ⟨p,proof,off⟩ := (Nested.inBlock h.supply h.site h.valid extra all ih).2 path false
  exact ⟨p,proof.run,off⟩

private theorem statement (h : Inputs ctx (.production .StatementListItem ts ρ
    [.production .Statement us σ ys])) (path : List Nat) :
    Clean ctx (.production .StatementListItem ts ρ [.production .Statement us σ ys]) path := by
  cases label : isLabelledFunction (.production .Statement us σ ys)
  · have sub := h.site.down ⟨[0],rfl⟩
    have yes := Total.control Total.cleared sub (Bool.or_eq_false_iff.mp h.safe).1 label
    have valid := Jumps.child_valid h.valid (by decide) (.head _)
    obtain ⟨p,compiled,info⟩ := Nested.branch h.supply h.site ⟨[0],rfl⟩ valid yes (0::path) false
    exact ⟨p,FunctionBody.pass .item compiled,info.noResource⟩
  · exact special h (Bool.or_eq_true_iff.mpr (.inr (Total.Hoist.labelled h.site label))) path

private theorem declaration (h : Inputs ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ ys])) (path : List Nat) :
    Clean ctx (.production .StatementListItem ts ρ [.production .Declaration us σ ys]) path := by
  obtain ⟨_,p⟩ := Total.generated (h.site.down ⟨[0],rfl⟩)
  obtain ⟨a,m,fit⟩ := Total.row p rfl (by decide)
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases fit <;> rename_i last <;> cases last
  · exact special h (by simp [Nested.special,Total.Hoist.declaration h.site]) path
  · exact special h (by simp [Nested.special,Total.Hoist.localClass h.site]) path
  · obtain ⟨p,compiled,_,_,_,off⟩ := StaticSeries.declaration_item h.supply.toSupply
      (.self _) h.valid (Nested.lexical h.site) (Total.lexical_plain h.clear) path false
    exact ⟨p,compiled,off⟩

private theorem cleanItem (h : Inputs ctx (.production .StatementListItem ts ρ xs))
    (path : List Nat) : Clean ctx (.production .StatementListItem ts ρ xs) path := by
  obtain ⟨_,p⟩ := Total.generated h.site
  obtain ⟨a,m,fit⟩ := Total.row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> cases fit <;> rename_i last <;> cases last
  · exact statement h path
  · exact declaration h path

/-- Reassemble the real list, preserving the source addresses used for
function, class and template sites. A nested resource does not set the
flag of a statement that encloses its scope. -/
private theorem cleanList {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (h : Inputs ctx (.production .StatementList ts ρ xs)) (path : List Nat) :
    ∃ ps, compile ctx.realm ctx.opts (.production .StatementList ts ρ xs) path ctx.cfg false =
      .ok (.items ps) ∧ ps.any ScriptBody.usingDecl = false := by
  obtain ⟨_,p⟩ := Total.generated h.site
  obtain ⟨a,m,fit⟩ := Total.row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases fit with | call _ rest =>
    cases rest
    have one := h.sub (.head _) (Bool.or_eq_false_iff.mp h.safe).1 (Bool.or_eq_false_iff.mp h.clear).1
    obtain ⟨p,compiled,off⟩ := cleanItem one (0::path)
    exact ⟨[p],FunctionBody.pass .list compiled,by simp [off]⟩
  · cases fit with | call _ rest =>
    cases rest with | call _ last =>
    cases last
    obtain ⟨first,more⟩ := Bool.or_eq_false_iff.mp h.safe
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp h.clear
    have prior := h.sub (.head _) first left
    have newer := h.sub (.tail _ (.head _)) (Bool.or_eq_false_iff.mp more).1
      (Bool.or_eq_false_iff.mp right).1
    obtain ⟨ps,assembled,old⟩ := cleanList prior (0::path)
    obtain ⟨p,compiled,off⟩ := cleanItem newer (1::path)
    exact ⟨ps ++ [p],FunctionBody.Series.more (ctx := ctx) assembled (by rw [Bool.and_false]; exact compiled),
      by simp [off,old]⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

/-- The top-level resource guard in PerformEval cannot fail for the
compiled statement list of a checked, nonempty eval script. -/
theorem noUsing (ok : Accepted (.eval d) f src (tree ts us ρ σ x))
    (site : Nested.Site ctx (tree ts us ρ σ x))
    (s : Directive.Supply ctx (tree ts us ρ σ x)) (v : Valid ctx (tree ts us ρ σ x))
    (result : FunctionLists.Result ctx x [0,0] false ps) :
    ps.any ScriptBody.usingDecl = false := by
  obtain ⟨_,_,_,rfl⟩ := result.shape
  obtain ⟨safe,clear⟩ := bodyChecks ok rfl
  have body := v.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have valid := body.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have input : Inputs ctx _ := ⟨site.down ⟨[0,0],rfl⟩,Nested.supply_down s ⟨[0,0],rfl⟩,
    valid,safe,clear⟩
  obtain ⟨_,assembled,off⟩ := cleanList input [0,0]
  rw [result.run] at assembled
  cases assembled
  exact off

end Ecma262.Runtime.EvalCoverage

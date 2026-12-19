module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Family
public import Ecma262.Runtime.StatementAudit.BlocksCompiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy lower outward innerNames)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {ctx : Context} {root x y : Node} {ts us vs ws a b : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys : List Node} {path : List Nat} {tail : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p : ScriptBody}


structure Element (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) (p : ScriptBody) (allow : Bool := false) : Prop where
  run : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p)
  normal : Normal x [p]
  top : StatementAudit.Matches x [p]
  brk : allow = false → p.freeBreak = false
  cont : allow = false → p.freeContinue = false

theorem Element.item (h : Element ctx x path tail p) : Item ctx x path tail :=
  ⟨p,h.run,h.top,h.brk rfl,h.cont rfl⟩

theorem leaf (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (pos : Within root x) (v : Valid ctx x) (yes : Conditions.direct x = true)
    (path : List Nat) (tail : Bool) : ∃ p, Element ctx x path tail p := by
  rcases Bool.or_eq_true_iff.mp yes with old|branch
  · rcases Bool.or_eq_true_iff.mp old with stmt|decl
    · have data : (∃ t e cs, x = .production .StatementListItem t e cs) ∧
          scopes x = .ok (.same {}) := by
        unfold Series.item at stmt
        split at stmt <;> try contradiction
        split at stmt <;> first | contradiction | exact ⟨⟨_,_,_,rfl⟩,rfl⟩
      obtain ⟨⟨_,_,_,rfl⟩,empty⟩ := data
      obtain ⟨run,compiled⟩ := Series.item_compiled ⟨s.grammar pos,v⟩ stmt
        (Expressions.of_smaller s.smaller pos) path tail
      exact ⟨_,compiled,⟨_,empty,rfl,rfl⟩,⟨_,empty,rfl,rfl⟩,fun _ => rfl,fun _ => rfl⟩
    · rcases Bool.or_eq_true_iff.mp decl with ordinary|added
      · obtain ⟨p,h⟩ := StaticSeries.declarations s pos v checked ordinary path tail
        refine ⟨_,h.compiled,h.normal,h.names,?_,?_⟩
        all_goals intro; cases h.action <;> rfl
      · obtain ⟨p,h⟩ := StaticSeries.Resources.disposable s pos v checked added path tail
        obtain ⟨_,_,_,_,rfl⟩ := h.action
        exact ⟨_,h.compiled,h.normal,h.names,fun _ => rfl,fun _ => rfl⟩
  · unfold Conditions.conditional at branch
    split at branch
    · have form := Conditions.arm_of_test branch
      obtain ⟨run,done⟩ := form.compiled s (pos.child (.head _)).position
        (v.child (.head _) (by intro rest; cases ctx.cfg.strict <;> rfl)) (0::path) tail
      refine ⟨{code := run},?_,⟨_,form.empty,rfl,rfl⟩,⟨_,form.empty,rfl,rfl⟩,fun _ => rfl,fun _ => rfl⟩
      cases tail <;> exact pass .item done
    · contradiction

structure Rows (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) (ps : List ScriptBody) (allow : Bool := false) : Prop where
  run : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.items ps)
  normal : Normal x ps
  closed : allow = false → StatementAudit.Blocks.Closed ps

variable {allow : Bool}

theorem one (h : Element ctx (.production .StatementListItem us σ ys) (0::path)
    (Tail.child .StatementList [.production .StatementListItem us σ ys] 0 && tail) p allow) :
    Rows ctx (.production .StatementList ts ρ [.production .StatementListItem us σ ys]) path tail [p] allow := by
  refine ⟨pass .list h.run,h.normal,?_⟩
  intro off q mem
  cases List.mem_singleton.mp mem
  exact ⟨h.brk off,h.cont off⟩

theorem more (h : Rows ctx (.production .StatementList us σ xs) (0::path)
    (Tail.child .StatementList [.production .StatementList us σ xs,.production .StatementListItem vs τ ys] 0 && tail) ps allow)
    (e : Element ctx (.production .StatementListItem vs τ ys) (1::path)
    (Tail.child .StatementList [.production .StatementList us σ xs,.production .StatementListItem vs τ ys] 1 && tail) p allow) :
    Rows ctx (.production .StatementList ts ρ [.production .StatementList us σ xs,
      .production .StatementListItem vs τ ys]) path tail (ps ++ [p]) allow := by
  refine ⟨Series.more (ctx := ctx) h.run e.run,?_,?_⟩
  · obtain ⟨l,el,ll,vl⟩ := h.normal
    obtain ⟨d,ed,ld,vd⟩ := e.normal
    refine ⟨l.append d,?_,?_,?_⟩
    · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
      rw [el,ed]; rfl
    · rw [StatementAudit.Blocks.lex_append]; exact StatementAudit.names_append ll ld
    · rw [StatementAudit.Blocks.vars_append]; exact StatementAudit.names_append vl vd
  · intro off q mem
    rcases List.mem_append.mp mem with before|last
    · exact h.closed off q before
    cases List.mem_singleton.mp last
    exact ⟨e.brk off,e.cont off⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks

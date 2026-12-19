module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Commands
public import Ecma262.Runtime.StatementAudit.SwitchCompiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys : List ScriptBody} {a b : Declarations.Result} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys : List ScriptBody} {path : List Nat} {allow : Bool} {ps : List ScriptBody} {a b : Declarations.Result}

open StatementAudit (names_append)
def Clean (allow : Bool) (ps : List ScriptBody) :=
  ∀ p ∈ ps, (allow = false → p.freeContinue = false) ∧ p.usingDecl = false

/-- A switch consumes unlabelled breaks, unlike an ordinary block.
Clause bodies retain their lexical declarations for the common scope. -/
def Agrees (allow : Bool) (source : Declarations.Result) (ps : List ScriptBody) :=
  (∃ sc, source = .ok sc ∧
    namesOf sc.normal.lexicalSources = .ok (StatementAudit.Blocks.lex ps) ∧
    namesOf sc.normal.variables = .ok (StatementAudit.Blocks.vars ps)) ∧ Clean allow ps

theorem Agrees.append (p : Agrees allow a xs) (q : Agrees allow b ys) :
    Agrees allow (StatementAudit.Switch.append a b) (xs ++ ys) := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  obtain ⟨⟨r,rfl,rl,rv⟩,rc⟩ := q
  rw [Agrees,StatementAudit.Blocks.lex_append,StatementAudit.Blocks.vars_append]
  exact ⟨⟨l.append r,rfl,names_append ll rl,names_append lv rv⟩,
    by simpa only [Clean,List.forall_mem_append] using And.intro lc rc⟩

theorem Agrees.normal (p : Agrees allow a xs) : Agrees allow (StatementAudit.Switch.normal a) xs := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  exact ⟨⟨.same l.normal,rfl,ll,lv⟩,lc⟩

theorem Agrees.flags (p : Agrees allow a xs) :
    (allow = false → (ScriptBody.list xs).freeContinue = false) ∧ (ScriptBody.list xs).usingDecl = false := by
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff]
  exact ⟨fun h x mem => (p.2 x mem).1 h,fun x m => (p.2 x m).2⟩

theorem Agrees.group (p : Agrees allow a xs) : Agrees allow (StatementAudit.Switch.normal a) [ScriptBody.list xs] := by
  have flags := p.flags
  obtain ⟨⟨l,eq,ll,lv⟩,lc⟩ := p.normal
  refine ⟨⟨l,eq,?_,?_⟩,by simpa [Clean] using flags⟩
  · simp only [StatementAudit.Blocks.lex,blockNames,ScriptBody.list,blockDecls,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact ll
  · simp only [StatementAudit.Blocks.vars,blockVars,ScriptBody.list,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact lv

theorem Agrees.empty : Agrees allow (.ok (.same {})) [{code := .empty}] :=
  ⟨⟨_,rfl,rfl,rfl⟩,by simp [Clean]⟩



variable {ns ms : List Node}

theorem down (site : Site ctx root (.production k ts ρ ns))
    (kind : k ∈ [.Statement,.BreakableStatement,.SwitchStatement,.CaseBlock,.CaseClauses,
      .CaseClause,.DefaultClause,.StatementList,.StatementListItem])
    (mem : y ∈ ns) : Site ctx root y := by
  refine ⟨site.supply,(site.here.child mem).position,site.valid.child mem ?_⟩
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> cases y <;> rfl

theorem oneItem (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (yes : item offer x = true) (ih : Supply (Nested ctx root allow) x)
    (path : List Nat) (tail : Bool) :
    ∃ p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧
      Agrees allow (scopes x) [p] := by
  unfold item at yes
  split at yes
  · rename_i ts ρ us σ ns
    rcases Bool.or_eq_true_iff.mp yes with yes|extra
    case inr =>
      obtain ⟨p,h,no⟩ := added _ site.here site.valid rfl extra path tail
      refine ⟨p,h.run,h.normal,?_⟩
      intro q member
      cases List.mem_singleton.mp member
      exact ⟨fun _ => h.cont rfl,no⟩
    have below := down site (by decide) (.head _)
    obtain ⟨p,run,exp,ct⟩ := nestedPart below.supply below.here below.valid yes (ih.down rfl (.head _)) (0::path) tail
    obtain ⟨q,h⟩ := toElement (ts := ts) (ρ := ρ) (ctx := ctx) (allow := true) ⟨p,run,exp⟩
    have same := h.run
    rw [StatementAudit.compile_wrapper (by decide)] at same
    cases same.symm.trans run
    exact ⟨_,h.run,h.normal,by simpa [Clean] using And.intro ct exp.noResource⟩
  · rcases Bool.or_eq_true_iff.mp yes with yes|extra
    case inr =>
      obtain ⟨p,h,no⟩ := added _ site.here site.valid rfl (Bool.and_eq_true_iff.mp extra).1 path tail
      refine ⟨p,h.run,h.normal,?_⟩
      intro q member
      cases List.mem_singleton.mp member
      exact ⟨fun _ => h.cont rfl,no⟩
    obtain ⟨p,h⟩ := StaticSeries.declarations site.supply site.here site.valid checked yes path tail
    refine ⟨p,h.compiled,h.normal,?_⟩
    cases h.action with
    | var => exact fun q mem => by cases List.mem_singleton.mp mem; exact ⟨fun _ => rfl,rfl⟩
    | lex _ _ normal _ => exact fun q mem => by cases List.mem_singleton.mp mem; exact ⟨fun _ => rfl,normal⟩
  · contradiction

theorem sequenceCode {x : Node} (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (yes : rows offer x = true) (ih : Supply (Nested ctx root allow) x) (path : List Nat) (tail : Bool) :
    ∃ ps, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.items ps) ∧
      Agrees allow (scopes x) ps := by
  rw [rows.eq_def] at yes
  split at yes <;> subst_vars
  · rename_i ts ρ us σ ys
    obtain ⟨p,run,h⟩ := oneItem (down site (by decide) (.head _)) checked added yes
      (ih.down rfl (.head _)) (0::path) (Tail.child .StatementList [.production .StatementListItem us σ ys] 0 && tail)
    exact ⟨[p],FunctionBody.pass .list run,h⟩
  · rename_i ts ρ us σ xs vs τ ys
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    let cs := [Node.production .StatementList us σ xs,.production .StatementListItem vs τ ys]
    obtain ⟨ps,done,h⟩ := sequenceCode (down site (by decide) (.head _)) checked added a
      (ih.down rfl (.head _)) (0::path) (Tail.child .StatementList cs 0 && tail)
    obtain ⟨p,run,l⟩ := oneItem (down site (by decide) (.tail _ (.head _))) checked added b
      (ih.down rfl (.tail _ (.head _))) (1::path) (Tail.child .StatementList cs 1 && tail)
    exact ⟨ps++[p],FunctionBody.Series.more (ctx := ctx) done run,h.append l⟩
  · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch

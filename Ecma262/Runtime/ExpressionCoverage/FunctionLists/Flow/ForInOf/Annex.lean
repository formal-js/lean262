module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
public import Ecma262.Runtime.StatementAudit.ForLoops.Annex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Annex
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

/-- Annex B.3.5 is a local, non-strict, non-module extension. -/
def enabled (ctx : Context) : Bool :=
  !(ctx.cfg.strict || ctx.cfg.moduleGoal || !(ctx.cfg.annexB || ctx.realm.browser))

def header (_ts : Grammar.Stream) (_ρ : Env) : List Node → Bool
  | [.terminal f,.terminal lp,.terminal v,id@(.production .BindingIdentifier ..),
      .production .Initializer ..,.terminal op,.production .Expression ..,
      .terminal rp,.production .Statement ..] =>
    spelling f == [102,111,114] && spelling lp == [40] && spelling v == [118,97,114] &&
    spelling op == [105,110] && spelling rp == [41] && validIdentifier false false id
  | _ => false

theorem safe (pass : header us σ xs = true)
    (children : ∀ a α ys, Node.production .Statement a α ys ∈ xs →
      Jumps.Safe true (.production .Statement a α ys)) :
    Jumps.Safe true (.production .ForInOfStatement us σ xs) := by
  unfold header at pass
  split at pass
  · intro q l en
    have child := children _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    change (Labels.inspect q (.production .Statement _ _ _) (Labels.clearPending q l) || false) = false
    rw [child q _ (by cases q <;> exact en)];rfl
  · contradiction

theorem shape (pass : header us σ xs = true) :
    xs.map position = ForOfAudit.initialized.map some := by
  unfold header at pass
  split at pass
  · simp only [Bool.and_eq_true,beq_iff_eq] at pass
    obtain ⟨⟨⟨⟨⟨kw,l⟩,v⟩,op⟩,r⟩,_⟩ := pass
    simp only [List.map,position,ForOfAudit.initialized,kw,l,v,op,r]
    rfl
  · contradiction

private theorem allowed (pass : header us σ xs = true) (mem : Node.production nt ts ρ ys ∈ xs) :
    nt = .BindingIdentifier ∨ nt = .Initializer ∨ nt = .Expression ∨ nt = .Statement := by
  unfold header at pass
  split at pass
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with a|a|a|a|a|a|a|a|a <;> cases a <;> decide
  · contradiction

/-- With this exact syntactic head and a valid identifier, the local
early-error check succeeds precisely in the Annex B context. -/
theorem accepted_iff (pass : header us σ xs = true) :
    accepted ctx.realm ctx.opts ctx.cfg (.production .ForInOfStatement us σ xs) = .ok () ↔
      enabled ctx = true := by
  unfold header at pass
  split at pass
  · simp only [Bool.and_eq_true,beq_iff_eq] at pass
    obtain ⟨⟨⟨⟨⟨kw,l⟩,v⟩,op⟩,r⟩,id⟩ := pass
    cases off : ctx.cfg.strict <;> cases mod : ctx.cfg.moduleGoal <;>
      cases web : ctx.cfg.annexB || ctx.realm.browser <;>
      simp [enabled,accepted,validStatementNode,StatementErrors.checkIteration,StatementErrors.direct,
      StatementErrors.checkForInInitializer,StatementErrors.initializedForIn?,Supplemental.terminal,
      guard,Node.children,Node.symbol,off,mod,web,kw,l,v,op,r,id]
    rfl
  · contradiction

theorem checked (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (permitted : enabled ctx = true)
    (pass : header us σ xs = true) :
    Checked ctx.realm ctx.opts ctx.cfg (.production .ForInOfStatement us σ xs) := by
  have expr : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal
      (ctx.realm.browser || ctx.opts.legacyCallTargets) (.production .ForInOfStatement us σ xs) = true := by
    have mode : StrictMode.mode ctx.cfg.strict (.production .ForInOfStatement us σ xs) = ctx.cfg.strict := by
      cases ctx.cfg.strict <;> rfl
    have yes := v.here.1
    rw [mode] at yes
    exact yes
  refine ⟨?_,expr,((Supplemental.complete_iff _).mp v.complete).1⟩
  exact (accepted_iff pass).mpr permitted

def Target (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) : Prop :=
  ∃ b, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body b) ∧
    varDeclaredNames x = .ok ((blockVars b).flatMap IR.VarDecl.names)

theorem ordinary (h : Branch ctx true x path tail) : Target ctx x path tail := by
  obtain ⟨b,code,info⟩ := h
  obtain ⟨_,sc,names⟩ := info.source
  refine ⟨b,code,?_⟩
  rw [info.vars]
  unfold varDeclaredNames
  rw [sc];exact names

def Bodies (ctx : Context) (root : Node) (xs : List Node) :=
  ∀ a α ys, Node.production .Statement a α ys ∈ xs → ∀ path tail,
    Within root (.production .Statement a α ys) →
    Valid ctx (.production .Statement a α ys) → Target ctx (.production .Statement a α ys) path tail

def Extra (ctx : Context) (root : Node) (offer : Node → Bool) :=
  ∀ {a α ys}, Within root (.production .Statement a α ys) →
    Valid ctx (.production .Statement a α ys) → offer (.production .Statement a α ys) = true →
    ∀ path tail, Target ctx (.production .Statement a α ys) path tail

theorem each (s : ParameterOperands.Supply ctx root)
    (pos : Within root (.production .ForInOfStatement us σ xs))
    (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (pass : header us σ xs = true)
    (children : Bodies ctx root xs)
    (path : List Nat) (tail : Bool) :
    Each ctx xs xs path tail 0 true := by
  intro i nt t e ns h
  rw [Nat.zero_add]
  have mem := List.mem_of_getElem? h
  have here := pos.child mem
  have seen := child_valid v (by decide) mem
  have input : Input ctx nt (.production nt t e ns) := ⟨s.grammar here.position,seen⟩
  have m := allowed pass mem
  by_cases stmt : nt = .Statement
  · subst nt
    obtain ⟨b,done,info⟩ := children _ _ _ mem (i::path) (Tail.child .ForInOfStatement xs i && tail)
      here.position seen
    refine ⟨.body b,done,.body info,?_⟩
    rintro _ eq
    cases eq
    simp [StatementAudit.ForLoops.bodyVars,blockVars,List.filter_filter]
  have no : Tail.child .ForInOfStatement xs i = false := by
    simp [Tail.child,h,Node.symbol,stmt]
  rw [no,Bool.false_and]
  rcases m with rfl|rfl|rfl|rfl
  · obtain ⟨name,bound,done⟩ := StatementAudit.BindingPatterns.identifier input s.strict here.position s.agree (i::path)
    exact ⟨.name name,done,.id bound,by intro _ e;contradiction⟩
  · obtain ⟨e,done⟩ := Yield.initializer input
      (fun _ m => (s.smaller _ (here.position.child m)).get (by decide)) (i::path) false
    exact ⟨.expr e,done,.init,by intro _ e;contradiction⟩
  · obtain ⟨e,done,_⟩ := (s.smaller _ here).typed (by decide) (by decide) input (i::path) false
    exact ⟨.expr e,done,.expr,by intro _ e;contradiction⟩
  · contradiction


open StatementAudit.ForLoops (fromBody annexScope annexPieces bodyVars)

theorem leaf (s : ParameterOperands.Supply ctx root)
    (permitted : enabled ctx = true)
    (pos : Within root (.production .ForInOfStatement us σ xs))
    (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : Bodies ctx root xs) :
    Branch ctx allow (.production .ForInOfStatement us σ xs) path tail := by
  have valid := checked v permitted pass
  obtain ⟨_,pieces,items,clean⟩ := parts (shape pass) (each s pos v pass children path tail)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,name,init,rhs,part,rfl,rfl,id,body⟩ :=
    annexPieces items
  obtain ⟨sc,done,names⟩ := fromBody body
  have usable := valid.annex rfl rfl
  have keep := clean (.body part) (by simp [ForOfAudit.annexParts]) part rfl
  refine ⟨initializedForIn name init rhs part,?_,⟨_,annexScope done,?_⟩,
    rfl,rfl,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
  · rw [ForOfAudit.compile_annex valid.expr valid.valid pieces,usable];rfl
  · exact StatementAudit.names_append (StatementAudit.ForLoops.one id) names
  · simp only [bodyVars,ite_true,blockVars] at keep
    simp [blockVars,initializedForIn,ScriptSyntax.loopBody,keep]

/-- Initialized for-in in a locally eligible function body. -/
theorem compiled (s : ParameterOperands.Supply ctx root) (_checked : StaticSeries.Checked root)
    (permitted : enabled ctx = true)
    (pos : Within root (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]))
    (v : Valid ctx (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : Bodies ctx root xs) :
    Branch ctx allow (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]) path tail := by
  have atLoop := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
  have valid := Jumps.child_valid (Jumps.child_valid (Jumps.child_valid v (by decide)
    (.head _)) (by decide) (.head _)) (by decide) (.head _)
  obtain ⟨p,run,exp⟩ := leaf (allow := allow) s permitted atLoop valid pass (0::0::0::path) tail children
  obtain ⟨ds,sc,names⟩ := exp.source
  refine ⟨p,Jumps.loop run,⟨ds,?_,names⟩,exp.lex,exp.localScope,exp.noResource,exp.vars,exp.clear⟩
  change only (scopes (.production .ForInOfStatement us σ xs)) = _
  rw [sc];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Annex

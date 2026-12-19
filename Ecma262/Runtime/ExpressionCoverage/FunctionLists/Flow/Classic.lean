module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
open Grammar ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (classicParts fromBody conflict scope Checked Content)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {root : Node} {ts us br it : Grammar.Stream} {ρ σ φ κ : Env}
    {xs ys : List Node} {path : List Nat} {tail allow : Bool}

def StatementReady (ctx : Context) (root : Node) (xs : List Node) (tail : Bool) :=
  ∀ a α ys, Node.production .Statement a α ys ∈ xs → ∀ path,
    Within root (.production .Statement a α ys) → Valid ctx (.production .Statement a α ys) →
      Branch ctx true (.production .Statement a α ys) path tail

private theorem each (s : ParameterOperands.Supply ctx root) (lex : StaticSeries.Checked root)
    (pos : Within root (.production .ForStatement us σ xs))
    (v : Valid ctx (.production .ForStatement us σ xs))
    (pass : header us σ xs = true) (children : StatementReady ctx root xs tail) :
    Each ctx xs path tail 0 := by
  intro i nt t e ns idx
  rw [Nat.zero_add]
  have mem := List.mem_of_getElem? idx
  have sub := pos.child mem
  have valid : Valid ctx (.production nt t e ns) := by
    refine v.child mem ?_
    intro rest
    cases ctx.cfg.strict <;> rfl
  have site : StaticSeries.Site ctx root (.production nt t e ns) := ⟨s,sub.position,valid⟩
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 _ mem
  unfold child at good
  split at good <;> try contradiction
  · rename_i eq
    cases eq
    obtain ⟨expr,code⟩ := Jumps.expression s sub valid (i::path) false
    refine ⟨.expr expr,?_,.expr,fun _ bad => by contradiction⟩
    cases tail <;> exact code
  · rename_i eq
    cases eq
    obtain ⟨items,run,sc⟩ := StaticSeries.entries (v := true) site (i::path)
    obtain ⟨ds,eq,names⟩ := sc rfl
    refine ⟨.bindings items,?_,.variables (vs := ds) eq ?_,fun _ bad => by contradiction⟩
    · cases tail <;> exact run.compiled
    · rw [names]
      simp [ScriptSyntax.variables,DeclarationAudit.names,List.flatMap_map,IR.VarDecl.names]
  · rename_i eq
    cases eq
    obtain ⟨kind,items,bound,done⟩ := lexical site lex good (i::path)
    refine ⟨.body (DeclarationAudit.lexicalBody ctx.cfg.strict kind items),?_,.lexical ?_,?_⟩
    · cases tail <;> exact done
    · simpa [DeclarationAudit.lexicalBody,Function.comp_def] using bound
    · intro p eq; cases eq; rfl
  · rename_i eq
    cases eq
    obtain ⟨p,run,exp⟩ := children _ _ _ mem (i::path) sub.position valid
    obtain ⟨ds,sc,names⟩ := exp.source
    refine ⟨.body p,?_,.body ?_,?_⟩
    · cases tail <;> exact run
    · unfold varDeclaredNames
      rw [sc]
      exact names
    · intro b eq; cases eq; exact exp.vars

private theorem no_functions (init : Initial) (p : ScriptBody) (test update : Option Syntax.Expr)
    (clean : blockVars p = p.variables) :
    blockVars (classic ctx.cfg init test update p) =
      (classic ctx.cfg init test update p).variables := by
  unfold blockVars at clean
  cases init <;> simp [blockVars,classic,loopBody,Initial.vars,clean,ScriptSyntax.variables,
    List.filter_map,Function.comp_def]
  rw [List.filter_eq_self.mpr (by simp)]

theorem leaf (s : ParameterOperands.Supply ctx root) (lex : StaticSeries.Checked root)
    (pos : Within root (.production .ForStatement us σ xs))
    (v : Valid ctx (.production .ForStatement us σ xs))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : StatementReady ctx root xs tail) :
    Branch ctx allow (.production .ForStatement us σ xs) path tail := by
  have valid : Checked ctx.realm ctx.opts ctx.cfg (.production .ForStatement us σ xs) :=
    ⟨checked pass _ _ _,by exact v.here.1,((Supplemental.complete_iff _).mp v.complete).1⟩
  obtain ⟨head,test,inc,layout⟩ := shape (s.grammar pos)
  obtain ⟨_,pieces,items,clean⟩ := parts layout (each (path := path) s lex pos v pass children)
  obtain ⟨f,l,first,init,vs,tests,a,updates,b,semi,rp,t,e,ns,part,rfl,rfl,start,x,y,body⟩ :=
    classicParts items
  obtain ⟨sc,done,names⟩ := fromBody body
  have noClash := conflict start x y body valid
  have keep := clean (.body part) (by simp [forParts]) part rfl
  refine ⟨classic ctx.cfg init a b part,?_,⟨_,scope start x y done,?_⟩,rfl,rfl,rfl,
    no_functions (ctx := ctx) init part a b keep,fun _ => ⟨rfl,rfl⟩⟩
  · rw [compile_for valid.valid pieces,noClash]; rfl
  · change namesOf _ = .ok (((init.vars ctx.cfg) ++ part.variables).flatMap IR.VarDecl.names)
    rw [List.flatMap_append]; exact StatementAudit.names_append start.names names

/-- A classic loop consumes the open jumps of its body. Only the
variable-scoped bindings from its header and body escape, in that
order. Both the executable code and the source list retain duplicates. -/
theorem compiled (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (pos : Within root (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForStatement us σ xs]]]))
    (v : Valid ctx (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForStatement us σ xs]]]))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : StatementReady ctx root xs tail) :
    Branch ctx allow (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForStatement us σ xs]]]) path tail := by
  have atLoop := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
  have valid := Jumps.child_valid (Jumps.child_valid (Jumps.child_valid v (by decide)
    (.head _)) (by decide) (.head _)) (by decide) (.head _)
  obtain ⟨p,run,exp⟩ := leaf (allow := allow) s checked atLoop valid pass (0::0::0::path) tail children
  obtain ⟨ds,sc,names⟩ := exp.source
  refine ⟨p,Jumps.loop run,⟨ds,?_,names⟩,exp.lex,exp.localScope,exp.noResource,exp.vars,exp.clear⟩
  change only (scopes (.production .ForStatement us σ xs)) = _
  rw [sc];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic

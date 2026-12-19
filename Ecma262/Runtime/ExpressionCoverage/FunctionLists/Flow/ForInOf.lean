module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Translate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

open StatementAudit.ForLoops (fromBody enumerateParts enumerationScope validTarget)

private theorem noFunctions (mode : Mode) (lhs : Lhs) (body : ScriptBody) (rhs : Syntax.Expr)
    (clean : blockVars body = body.variables) :
    blockVars (ForOfAudit.assembled cfg mode lhs rhs body) =
      (ForOfAudit.assembled cfg mode lhs rhs body).variables := by
  unfold blockVars at clean
  cases lhs <;> simp [blockVars,ForOfAudit.assembled,loopBody,Lhs.vars,clean]

theorem leaf (s : ParameterOperands.Supply ctx root)
    (pos : Within root (.production .ForInOfStatement us σ xs))
    (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : Children ctx root xs) :
    Branch ctx allow (.production .ForInOfStatement us σ xs) path tail := by
  have valid := checked s v pass
  obtain ⟨mode,form,layout⟩ := shape (s.grammar pos) pass
  obtain ⟨_,pieces,items,clean⟩ := parts layout (each s pos v pass children path tail)
  obtain ⟨f,first,head,lhs,vs,op,u,a,zs,z,rp,t,e,ns,part,rfl,rfl,kw,open',target',sep,close,body⟩ :=
    enumerateParts items
  obtain ⟨sc,done,names⟩ := fromBody body
  have allowed := validTarget open' target' kw sep close body valid
  have keep := clean (.body part) (by simp [ForOfAudit.parts]) part rfl
  refine ⟨ForOfAudit.assembled ctx.cfg mode lhs z part,?_,
    ⟨_,enumerationScope open' target' done,?_⟩,rfl,rfl,rfl,noFunctions mode lhs part z keep,
    fun _ => ⟨rfl,rfl⟩⟩
  · rw [ForOfAudit.compile_standard valid.expr valid.valid pieces,allowed];rfl
  · change namesOf _ = .ok ((lhs.vars ++ part.variables).flatMap IR.VarDecl.names)
    rw [List.flatMap_append]
    exact StatementAudit.names_append target'.names names

/-- The nine ordinary iteration headers, preserving the actual child
indices and tail flag of the statement. Only var-scoped declarations
escape the loop, with those of the head preceding those of the body. -/
theorem compiled (s : ParameterOperands.Supply ctx root) (_checked : StaticSeries.Checked root)
    (pos : Within root (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]))
    (v : Valid ctx (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]))
    (pass : header us σ xs = true) (path : List Nat) (tail : Bool)
    (children : Children ctx root xs) :
    Branch ctx allow (.production .Statement ts ρ [.production .BreakableStatement br φ
      [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]) path tail := by
  have atLoop := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
  have valid := Jumps.child_valid (Jumps.child_valid (Jumps.child_valid v (by decide)
    (.head _)) (by decide) (.head _)) (by decide) (.head _)
  obtain ⟨p,run,exp⟩ := leaf (allow := allow) s atLoop valid pass (0::0::0::path) tail children
  obtain ⟨ds,sc,names⟩ := exp.source
  refine ⟨p,Jumps.loop run,⟨ds,?_,names⟩,exp.lex,exp.localScope,exp.noResource,exp.vars,exp.clear⟩
  change only (scopes (.production .ForInOfStatement us σ xs)) = _
  rw [sc];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf

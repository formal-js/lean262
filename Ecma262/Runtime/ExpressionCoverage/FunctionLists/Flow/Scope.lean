module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}


theorem empty (ctx : Context) (path : List Nat) (tail : Bool) :
    Branch ctx allow (.production .Statement us σ [.production .BlockStatement vs τ
      [.production .Block ws υ [.terminal a,.terminal b]]]) path tail := by
  refine ⟨result (legacy ctx.realm ctx.cfg) [],?_,Exports.block StatementAudit.Blocks.Normal.empty (by simp [StatementAudit.Blocks.Closed])⟩
  apply Jumps.wrap
  apply Blocks.enclose
  exact Blocks.block (by rfl) StatementAudit.Blocks.Normal.empty
    (l := (Node.terminal a).text) (u := (Node.terminal b).text)
    (ls := [.word (Node.terminal a).text,.word (Node.terminal b).text]) rfl (.inl ⟨rfl,rfl⟩)

theorem full (h : Blocks.Rows ctx (.production .StatementList t e ys) (1::0::0::path) tail ps allow)
    (yes : Blocks.Authorized ctx.realm ctx.cfg (.production .Block ws υ [.terminal a,.production .StatementList t e ys,.terminal b])) :
    Branch ctx allow (.production .Statement us σ [.production .BlockStatement vs τ [.production .Block ws υ
      [.terminal a,.production .StatementList t e ys,.terminal b]]]) path tail := by
  let list := Node.production .StatementList t e ys
  have names : Normal (.production .Block ws υ [.terminal a,list,.terminal b]) ps := by
    obtain ⟨sc,eq,l,v⟩ := h.normal
    refine ⟨.same sc.normal,?_,l,v⟩
    change (do return Scopes.same (← scopes list).normal : Declarations.Result) = _
    unfold list; rw [eq]; rfl
  have parts : pieces ctx.realm ctx.opts .Block [.terminal a,list,.terminal b] (0::0::path) ctx.cfg tail =
      .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
    have run := h.run
    unfold compile at run
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      show 0+1 = (1:Nat) from rfl,show Tail.child .Block [.terminal a,list,.terminal b] 1 = true from rfl,
      Bool.and_true,Bool.true_and,list,run]
    rfl
  exact ⟨_,Jumps.wrap (Blocks.enclose (Blocks.licensedBlock yes names parts (.inr rfl))),
    Exports.block names h.closed⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow

module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements
public import Ecma262.Runtime.LabelAudit.Compiler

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


namespace Named

theorem read (s : ParameterOperands.Supply ctx root)
    (v : Valid ctx (.production .LabelIdentifier vs τ xs)) :
    ∃ label, LabelAudit.decode ctx.cfg (.production .LabelIdentifier vs τ xs) = .ok label := by
  have primary : ExpressionErrors.checkPrimary ctx.cfg.strict ctx.cfg.moduleGoal false
      (.production .LabelIdentifier vs τ xs) = .ok () := by
    have same : StrictMode.mode ctx.cfg.strict (.production .LabelIdentifier vs τ xs) = ctx.cfg.strict := by
      cases ctx.cfg.strict <;> rfl
    rw [← same]; exact v.here.2
  simp only [ExpressionErrors.checkPrimary] at primary
  split at primary <;> try contradiction
  rename_i allowed
  cases value : identifierStringValue (.production .LabelIdentifier vs τ xs) with
  | none => rw [value] at primary; contradiction
  | some label =>
    refine ⟨label,?_⟩
    unfold LabelAudit.decode
    rw [s.strict,ite_eq_left allowed,value]

theorem labelWith {P : Bool → Prop} (s : ParameterOperands.Supply ctx root)
    (v : Valid ctx (.production .LabelIdentifier vs τ ys)) (mark : spelling sep = [58])
    (inner : ∃ p, compile ctx.realm ctx.opts (.production .Statement it φ xs) (0::2::0::path)
      ctx.cfg tail = .ok (.body p) ∧ Exports allow (.production .Statement it φ xs) p ∧ P p.freeContinue) :
    let x := Node.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal sep,.production .LabelledItem ws υ
        [.production .Statement it φ xs]]]
    ∃ p, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧ Exports allow x p ∧
      P p.freeContinue := by
  obtain ⟨name,decode⟩ := read s v
  obtain ⟨body,run,info,condition⟩ := inner
  obtain ⟨ds,sc,names⟩ := info.source
  let out := (LabelAudit.prepare .statement body).withLabel name
  refine ⟨out,?_,⟨⟨ds,?_,names⟩,info.lex,rfl,info.noResource,info.vars,info.clear⟩,condition⟩
  · apply Jumps.wrap
    have layout : LabelAudit.Layout .statement
        (.production .LabelledStatement us σ
          [.production .LabelIdentifier vs τ ys,.terminal sep,.production .LabelledItem ws υ
            [.production .Statement it φ xs]]) (.production .LabelIdentifier vs τ ys)
          (.production .Statement it φ xs) := .mk mark
    rw [layout.compile (answer := .ok body) (by exact run)]
    unfold LabelAudit.assemble
    rw [decode]
    rfl
  · change (do
      let sc ← scopes (.production .Statement it φ xs)
      return ⟨sc.normal.onlyVars,sc.top.onlyVars⟩ : Declarations.Result) = _
    rw [sc]; rfl

theorem label (s : ParameterOperands.Supply ctx root)
    (v : Valid ctx (.production .LabelIdentifier vs τ ys)) (mark : spelling sep = [58])
    (inner : Branch ctx allow (.production .Statement it φ xs) (0::2::0::path) tail) :
    Branch ctx allow (.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal sep,.production .LabelledItem ws υ
        [.production .Statement it φ xs]]]) path tail := by
  obtain ⟨p,run,info⟩ := inner
  obtain ⟨q,done,h,_⟩ := labelWith (ts := ts) (ρ := ρ) (us := us) (σ := σ) (ws := ws) (υ := υ)
    (allow := allow) (path := path) (tail := tail) (it := it) (φ := φ) (xs := xs)
    (P := fun _ => True) s v mark ⟨p,run,info,trivial⟩
  exact ⟨q,done,h⟩

theorem jump (s : ParameterOperands.Supply ctx root)
    (v : Valid ctx (.production .LabelIdentifier vs τ xs))
    (kind : k = .BreakStatement ∨ k = .ContinueStatement) :
    Branch ctx allow (.production .Statement ts ρ
      [.production k us σ [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]]) path tail := by
  obtain ⟨name,decode⟩ := read s v
  have id : compile ctx.realm ctx.opts (.production .LabelIdentifier vs τ xs) (1::0::path) ctx.cfg false =
      .ok (.name name) := by
    rw [LabelAudit.identifier _ rfl]
    unfold LabelAudit.decode at decode
    split at decode <;> try contradiction
    rename_i allowed
    rw [ite_eq_left allowed]
    cases e : identifierStringValue (.production .LabelIdentifier vs τ xs) <;>
      rw [e] at decode <;> cases decode <;> rfl
  have parts : pieces ctx.realm ctx.opts k [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi]
      (0::path) ctx.cfg tail = .ok [.word (spelling kw),.name name,.word (spelling semi)] := by
    unfold compile at id
    have noTail : Tail.child k [.terminal kw,.production .LabelIdentifier vs τ xs,.terminal semi] 1 = false := by
      rcases kind with rfl|rfl <;> rfl
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,noTail,Bool.and_false,Bool.false_and,Nat.reduceAdd,id]
    rcases kind with rfl|rfl <;> rfl
  rcases kind with rfl|rfl
  · refine ⟨{code := .break (some name)},?_,⟨[],rfl,rfl⟩,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
    apply Jumps.wrap
    conv =>
      lhs; whnf; arg 2
      change pieces ctx.realm ctx.opts .BreakStatement [_,_,_] (0::path) ctx.cfg tail
      rw [parts]
    rfl
  · refine ⟨{code := .continue (some name)},?_,⟨[],rfl,rfl⟩,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
    apply Jumps.wrap
    conv =>
      lhs; whnf; arg 2
      change pieces ctx.realm ctx.opts .ContinueStatement [_,_,_] (0::path) ctx.cfg tail
      rw [parts]
    rfl

theorem noFunction (h : isLabelledFunction (.production .Statement it φ xs) = false) :
    isLabelledFunction (.production .Statement ts ρ [.production .LabelledStatement us σ
      [.production .LabelIdentifier vs τ ys,.terminal sep,.production .LabelledItem ws υ
        [.production .Statement it φ xs]]]) = false := by
  change (((isLabelledFunction (.production .Statement it φ xs) || false) || false) || false) = false
  rw [h]; rfl

end Named
end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow

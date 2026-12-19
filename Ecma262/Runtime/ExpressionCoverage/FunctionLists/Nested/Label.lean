module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Web

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open Declarations
open StatementAudit.Blocks (lex vars Normal)

variable {ts us vs ws a sep : Stream} {ρ σ τ υ α : Env} {xs ys : List Node} {tail : Bool}

private theorem enabled (p : Site ctx (.production .LabelledItem ws υ
    [.production .FunctionDeclaration a α xs])) :
    LabelAudit.Kind.declaration.allowed (LabelAudit.effective ctx.realm ctx.cfg) = true := by
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := p
  obtain ⟨q,good,_,lower⟩ := Flow.validation_at ok found mode same (.self _)
  cases en : (ctx.cfg.annexB || ctx.realm.browser) <;> cases md : ctx.cfg.moduleGoal <;> cases q <;>
    simp [accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,en,md] at good
  all_goals first | contradiction | simp [LabelAudit.Kind.allowed,LabelAudit.effective,en,md,lower rfl]

def Linked (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) : Prop :=
  ∃ b sc, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body b) ∧
    scopes x = .ok sc ∧ sc.normal.variables = [] ∧ sc.top.lexicalSources = [] ∧
    namesOf sc.normal.lexicalSources = .ok (lex [b]) ∧ namesOf sc.top.variables = .ok (variables [b]) ∧
    b.lexical = [] ∧ vars [b] = [] ∧ b.freeBreak = false ∧ b.freeContinue = false ∧ b.usingDecl = false

def label (ts : Stream) (ρ : Env) (us : Stream) (σ : Env) (vs : Stream) (τ : Env) (ys : List Node)
    (sep ws : Stream) (υ : Env) (x : Node) : Node :=
  .production .Statement ts ρ [.production .LabelledStatement us σ
    [.production .LabelIdentifier vs τ ys,.terminal sep,.production .LabelledItem ws υ [x]]]

theorem attach (s : Directive.Supply ctx root) (p : Site ctx root) (ih : Induction root)
    (pos : Within root (label ts ρ us σ vs τ ys sep ws υ (.production .FunctionDeclaration a α xs)))
    (v : Valid ctx (label ts ρ us σ vs τ ys sep ws υ (.production .FunctionDeclaration a α xs)))
    (all : walk (label ts ρ us σ vs τ ys sep ws υ (.production .FunctionDeclaration a α xs)) = true)
    (mark : spelling sep = [58]) (h : header (.production .FunctionDeclaration a α xs) = true)
    (path : List Nat) (tail : Bool) :
    Linked ctx (label ts ρ us σ vs τ ys sep ws υ (.production .FunctionDeclaration a α xs)) path tail := by
  unfold label at *
  have outer := Jumps.child_valid v (by decide) (.head _)
  have idValid := outer.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have item := outer.child (.tail _ (.tail _ (.head _))) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have inside := item.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
  have here := ((pos.child (.head _)).position.child (.tail _ (.tail _ (.head _)))).position
  have legal := enabled (p.down here)
  have child := sub (sub (sub all (by decide) (.head _)) (by decide) (.tail _ (.tail _ (.head _))))
    (by decide) (.head _)
  obtain ⟨id,body,bound,run,lx,⟨create,varsEq⟩,br,ct,no,scope⟩ :=
    functionLeaf s p ih (here.child (.head _)).position inside h child (0::2::0::path) tail
  obtain ⟨name,decode⟩ := Flow.Named.read s.toSupply idValid
  let out := body.withLabel name
  refine ⟨out,_,?_,rfl,rfl,rfl,?_,?_,lx,?_,br,ct,no⟩
  · apply Jumps.wrap
    have layout : LabelAudit.Layout .declaration
        (.production .LabelledStatement us σ [.production .LabelIdentifier vs τ ys,
          .terminal sep,.production .LabelledItem ws υ [.production .FunctionDeclaration a α xs]])
        (.production .LabelIdentifier vs τ ys) (.production .FunctionDeclaration a α xs) := .mk mark
    rw [layout.compile (answer := .ok body) (by exact run)]
    unfold LabelAudit.assemble
    rw [decode,LabelAudit.checkItem,ite_eq_left legal]; rfl
  · change namesOf [.production .FunctionDeclaration a α xs] = .ok (lex [body])
    simp only [namesOf,List.mapM_cons,List.mapM_nil,bound]
    simp [lex,blockNames,ScriptBody.list,blockDecls,scope,lx,blockFunctions,varsEq]
  · change namesOf [.production .FunctionDeclaration a α xs] = .ok (variables [body])
    simp only [namesOf,List.mapM_cons,List.mapM_nil,bound]
    simp [StatementAudit.variables,varsEq];rfl
  · change vars [body] = []
    simp [vars,blockVars,ScriptBody.list,varsEq]

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

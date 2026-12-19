module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Label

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

theorem wrapLabel (s : Directive.Supply ctx root)
    (v : Valid ctx (.production .LabelIdentifier vs τ ys))
    (mark : spelling sep = [58])
    (body : Linked ctx (.production .Statement a α xs) (0::2::0::path) tail) :
    Linked ctx (label ts ρ us σ vs τ ys sep ws υ (.production .Statement a α xs)) path tail := by
  obtain ⟨b,sc,run,info,empty,_,_,top,lx,vsEq,br,ct,no⟩ := body
  obtain ⟨name,decode⟩ := Flow.Named.read s.toSupply v
  let out := (LabelAudit.prepare .statement b).withLabel name
  refine ⟨out,⟨sc.normal.onlyVars,sc.top.onlyVars⟩,?_,?_,empty,rfl,?_,top,lx,vsEq,br,ct,no⟩
  · apply Jumps.wrap
    have layout : LabelAudit.Layout .statement
        (.production .LabelledStatement us σ [.production .LabelIdentifier vs τ ys,
          .terminal sep,.production .LabelledItem ws υ [.production .Statement a α xs]])
        (.production .LabelIdentifier vs τ ys) (.production .Statement a α xs) := .mk mark
    rw [layout.compile (answer := .ok b) (by exact run)]
    unfold LabelAudit.assemble
    rw [decode]; rfl
  · change (do
      let ds ← scopes (.production .Statement a α xs)
      return ⟨ds.normal.onlyVars,ds.top.onlyVars⟩ : Declarations.Result) = _
    rw [info];rfl
  · rfl

theorem link (s : Directive.Supply ctx root) (p : Site ctx root) (ih : Induction root)
    (pos : Within root x) (v : Valid ctx x) (all : walk x = true) (yes : chain x = true)
    (path : List Nat) (tail : Bool) : Linked ctx x path tail := by
  fun_induction chain x generalizing path
  · obtain ⟨mark,h⟩ := Bool.and_eq_true_iff.mp yes
    exact attach s p ih pos v all (beq_iff_eq.mp mark) h path tail
  · rename_i step
    obtain ⟨mark,h⟩ := Bool.and_eq_true_iff.mp yes
    have outer := Jumps.child_valid v (by decide) (.head _)
    have idValid := outer.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
    have item := outer.child (.tail _ (.tail _ (.head _))) (fun _ => by cases ctx.cfg.strict <;> rfl)
    have inside := item.child (.head _) (fun _ => by cases ctx.cfg.strict <;> rfl)
    have here := ((pos.child (.head _)).position.child (.tail _ (.tail _ (.head _)))).position
    have child := sub (sub (sub all (by decide) (.head _)) (by decide) (.tail _ (.tail _ (.head _))))
      (by decide) (.head _)
    exact wrapLabel s idValid (beq_iff_eq.mp mark)
      (step (here.child (.head _)).position inside child h (0::2::0::path))
  · contradiction

theorem labelItem (s : Directive.Supply ctx x) (p : Site ctx x) (v : Valid ctx x)
    (yes : labelled x = true) (all : x.children.all walk = true) (ih : Induction x) :
    InBlock ctx x := by
  unfold labelled at yes
  split at yes
  · refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path tail
    obtain ⟨b,sc,run,info,empty,lexicalEq,normal,top,lx,vsEq,br,ct,no⟩ := link s p ih
      ((Within.self _).child (.head _)).position (Jumps.child_valid v (by decide) (.head _))
      (List.all_eq_true.mp all _ (.head _)) yes (0::path) tail
    refine ⟨b,⟨?_,⟨sc,info,normal,?_⟩,⟨sc,info,?_,top⟩,fun _ => br,fun _ => ct⟩,no⟩
    · cases tail <;> exact FunctionBody.pass .item run
    · rw [empty,vsEq];rfl
    · rw [lexicalEq];simp [StatementAudit.lexical,lx];rfl
  · contradiction

/-- An initialized var-for-in head is the only loop production without
the early error excluding a body that is a labelled function. Its
VarDeclaredNames use the normal projection, which has no such name. -/
theorem initializedBody (s : Directive.Supply ctx root) (p : Site ctx root)
    (every : checked root = true) (ih : Induction root) :
    Flow.ForInOf.Annex.Extra ctx root eligible := by
  intro ts ρ xs pos valid extra path tail
  have h : chain (.production .Statement ts ρ xs) = true := extra
  have below : walk (.production .Statement ts ρ xs) = true := by
    rw [equation]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,at_decl pos every extra⟩
  obtain ⟨b,sc,run,info,empty,_,_,_,_,vsEq,_⟩ := link s p ih pos valid below h path tail
  refine ⟨b,run,?_⟩
  unfold varDeclaredNames
  rw [info]
  have zero : (blockVars b).flatMap IR.VarDecl.names = [] := by
    simpa [vars,ScriptBody.list,blockVars] using vsEq
  rw [zero]
  change namesOf sc.normal.variables = _
  rw [empty];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

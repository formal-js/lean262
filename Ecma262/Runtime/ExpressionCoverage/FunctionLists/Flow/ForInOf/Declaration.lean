module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Binding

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

open ASI SourceAgreement.Localization Layouts

open DeclarationAudit (children_cons children_nil terminal compile_head)

theorem notLet {name : JSString} (good : StatementErrors.validLexicalNames [name] = true) :
    (name == lit "let") = false := by
  have h := (Bool.and_eq_true_iff.mp good).1
  change (![name].contains (lit "let")) = true at h
  apply Bool.eq_false_iff.mpr
  intro eq
  have same := eq_of_beq eq
  rw [same] at h
  have bad := (Bool.not_eq_true' _).mp h
  have yes : [lit "let"].contains (lit "let") = true := List.contains_iff_mem.mpr (.head _)
  rw [yes] at bad; contradiction

theorem declarationItem (s : ParameterOperands.Supply ctx root)
    (loc : Within root (.production .ForDeclaration ts ρ xs))
    (v : Valid ctx (.production .ForDeclaration ts ρ xs)) (path : List Nat)
    (legal : ∀ names, boundNames (.production .ForDeclaration ts ρ xs) = .ok names →
      StatementErrors.validLexicalNames names = true) :
    SolvedChild ctx path .ForDeclaration (.production .ForDeclaration ts ρ xs) := by
  obtain ⟨row,m,fit,tags,_⟩ := details (s.grammar loc) (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  let cfg := ctx.cfg
  rcases m with rfl|rfl|rfl
  · cases fit with
    | call head tail =>
      cases tail with
      | call raw last =>
        cases last
        obtain ⟨kind,_,shape⟩ := StatementAudit.Bindings.head head
        let word := DeclarationAudit.keyword kind
        have pos := (loc.child (.tail _ (.head _))).position
        have good := child_valid v (by decide) (.tail _ (.head _))
        obtain ⟨p,done,item⟩ := bindingItem s pos good (1::path)
        have run := compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForDeclaration) (ts := ts) (ρ := ρ) (by decide)
          (children_cons (compile_head shape) (children_cons done children_nil))
        cases item with
        | @varName _ _ _ name names =>
          have good := notLet (legal _ names)
          let mode := if word == [117,115,105,110,103] then some IR.Dispose.sync else none
          refine ⟨.forDecl (.lexical name (word != [108,101,116]) cfg.strict mode),?_,.decl names⟩
          rw [run]
          change (if (name == lit "let") then Except.error _ else _) = _
          rw [good]
          rfl
        | @varPattern _ _ _ pat names =>
          have valid := legal _ names
          have good : (pat.names.contains (lit "let") || !decide pat.names.Nodup) = false := by
            change ((!pat.names.contains (lit "let")) && decide pat.names.Nodup) = true at valid
            simp only [Bool.and_eq_true_iff,Bool.not_eq_true'] at valid
            rw [valid.1,valid.2];rfl
          refine ⟨.forDecl (.lexicalPattern pat.names (word != [108,101,116]) none pat),
            ?_,.decl names⟩
          rw [run]
          change (if (pat.names.contains (lit "let") || !decide pat.names.Nodup) then Except.error _ else _) = _
          rw [good]
          rfl
  · cases fit with
    | word w tail =>
      cases tail with
      | call raw last =>
        cases last
        simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,tag,symbol,List.cons.injEq,Tag.call.injEq,true_and,and_true] at tags
        subst_vars
        have pos := (loc.child (.tail _ (.head _))).position
        have good := child_valid v (by decide) (.tail _ (.head _))
        obtain ⟨name,names,done⟩ := bareBinding s pos good (1::path) rfl
        have good := notLet (legal _ names)
        refine ⟨.forDecl (.lexical name true cfg.strict (some .sync)),?_,.decl names⟩
        rw [compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForDeclaration) (by decide)
            (children_cons terminal (children_cons done children_nil)),w]
        change (if (name == lit "let") then Except.error _ else _) = _
        rw [good]
        rfl
  · cases fit with
    | word w tail =>
      cases tail with
      | word u tail =>
        cases tail with
        | call raw last =>
          cases last
          simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,tag,symbol,List.cons.injEq,Tag.call.injEq,true_and,and_true] at tags
          subst_vars
          have pos := (loc.child (.tail _ (.tail _ (.head _)))).position
          have good := child_valid v (by decide) (.tail _ (.tail _ (.head _)))
          obtain ⟨name,names,done⟩ := bareBinding s pos good (2::path) rfl
          have good := notLet (legal _ names)
          refine ⟨.forDecl (.lexical name true cfg.strict (some .async)),
            ?_,.decl names⟩
          rw [compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForDeclaration) (by decide)
              (children_cons terminal (children_cons terminal (children_cons done children_nil))),w,u]
          change (if (name == lit "let") then Except.error _ else _) = _
          rw [good]
          rfl


end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf

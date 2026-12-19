module

public import Ecma262.Runtime.ModuleCoverage.For.Binding

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.For
open Grammar SourceCode ScriptSyntax
open SourceAgreement.Localization Layouts
open StatementAudit.ForLoops (Item details compileNodeOf)
open DeclarationAudit (children_cons children_nil terminal compile_head)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {n top : Node} {src : Source} {ts : Grammar.Stream}
    {ρ : Env} {xs : List Node} {path : List Nat} {legacy : Bool}

/-- Use the parent's lexical-name check and the original parameter
environment. The two disposal forms admit a single identifier only. -/
theorem declaration (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .ForDeclaration ts ρ xs))
    (legal : ∀ names, boundNames (.production .ForDeclaration ts ρ xs) = .ok names →
      StatementErrors.validLexicalNames names = true) :
    Solved r opts path legacy .ForDeclaration (.production .ForDeclaration ts ρ xs) := by
  obtain ⟨row,m,fit,tags,_⟩ := details (site.input ok).generated (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  let cfg := ModuleBody.cfg r
  rcases m with rfl|rfl|rfl
  · cases fit with
    | call head tail =>
      cases tail with
      | call raw last =>
        cases last
        obtain ⟨kind,_,shape⟩ := StatementAudit.Bindings.head head
        let word := DeclarationAudit.keyword kind
        have sub := site.child (.tail _ (.head _))
        obtain ⟨p,done,item⟩ := binding (legacy := false) (path := 1::path) ok sub
        have run := compileNodeOf (nt := .ForDeclaration) (ts := ts) (ρ := ρ) (by decide)
          (children_cons (compile_head shape) (children_cons done children_nil))
        cases item with
        | @varName _ _ _ name names =>
          have good := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.notLet (legal _ names)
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
        have sub := site.child (.tail _ (.head _))
        obtain ⟨name,names,done⟩ := bare ok sub rfl (1::path)
        have good := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.notLet (legal _ names)
        refine ⟨.forDecl (.lexical name true cfg.strict (some .sync)),?_,.decl names⟩
        rw [compileNodeOf (nt := .ForDeclaration) (by decide)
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
          have sub := site.child (.tail _ (.tail _ (.head _)))
          obtain ⟨name,names,done⟩ := bare ok sub rfl (2::path)
          have good := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.notLet (legal _ names)
          refine ⟨.forDecl (.lexical name true cfg.strict (some .async)),
            ?_,.decl names⟩
          rw [compileNodeOf (nt := .ForDeclaration) (by decide)
              (children_cons terminal (children_cons terminal (children_cons done children_nil))),w,u]
          change (if (name == lit "let") then Except.error _ else _) = _
          rw [good]
          rfl

end Ecma262.Runtime.ModuleCoverage.For

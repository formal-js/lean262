module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Binding
public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Legality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

open DeclarationAudit (children_cons children_nil terminal compile_head)

theorem declarationItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (a : At r opts n path .ForDeclaration (.production .ForDeclaration ts ρ xs))
    (legal : ∀ names, boundNames (.production .ForDeclaration ts ρ xs) = .ok names →
      StatementErrors.validLexicalNames names = true) :
    Solved r opts n path legacy .ForDeclaration (.production .ForDeclaration ts ρ xs) := by
  obtain ⟨row,m,fit,tags,_⟩ := details a.input.generated (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  let cfg := config r (base r) n
  rcases m with rfl|rfl|rfl
  · cases fit with
    | call head tail =>
      cases tail with
      | call raw last =>
        cases last
        obtain ⟨kind,_,shape⟩ := Bindings.head head
        let word := DeclarationAudit.keyword kind
        have sub := a.down (i := 1) (by decide) rfl raw
        obtain ⟨p,done,item⟩ := bindingItem (legacy := false) ok clean sub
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
        have sub := a.down (i := 1) (by decide) rfl raw
        obtain ⟨name,names,done⟩ := bareBinding ok sub rfl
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
          have sub := a.down (i := 2) (by decide) rfl raw
          obtain ⟨name,names,done⟩ := bareBinding ok sub rfl
          have good := Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.notLet (legal _ names)
          refine ⟨.forDecl (.lexical name true cfg.strict (some .async)),
            ?_,.decl names⟩
          rw [compileNodeOf (nt := .ForDeclaration) (by decide)
              (children_cons terminal (children_cons terminal (children_cons done children_nil))),w,u]
          change (if (name == lit "let") then Except.error _ else _) = _
          rw [good]
          rfl

end Ecma262.Runtime.StatementAudit.ForLoops

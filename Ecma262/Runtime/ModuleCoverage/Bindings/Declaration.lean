module

public import Ecma262.Runtime.ModuleCoverage.Bindings.Entries
public import Ecma262.Runtime.StatementAudit.BlocksDeclarations
public import Ecma262.Runtime.ExpressionCoverage.Classes.Region

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Bindings
open Grammar SourceCode ScriptSyntax AnnexC
open DeclarationAudit (Entries names Head disposing lexicalBody)
open ExpressionCoverage (Within)
open Expressions (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {n x top : Node} {src : Source}
    {ts us a semi : Grammar.Stream} {ρ σ τ : Env} {xs ys : List Node} {path : List Nat}
    {kind : Declarations.Kind} {items : BindingList}

theorem start (ok : Accepted .module (sourceFeatures r opts) src n) (whereIs : Within n x)
    (test : ExpressionCoverage.Classes.Region.clean x = true) : Site r opts n x x :=
  ⟨whereIs,.self _,StatementAudit.BindingPatterns.Ready.of_smaller rfl
    (StatementAudit.BindingPatterns.aligned ok.parsed whereIs)
    (ExpressionCoverage.Classes.Region.smaller (CheckedTree.of_accepted ok) whereIs test _)⟩

theorem variableStatement (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Site r opts n top (.production .VariableStatement ts ρ xs)) (path : List Nat) :
    ∃ items, boundNames (.production .VariableStatement ts ρ xs) = .ok (names items) ∧
      DeclarationAudit.compile r opts (ModuleBody.cfg r) path (.production .VariableStatement ts ρ xs) =
        .ok (.body (variables true items)) := by
  obtain ⟨_,_,_,_,_,rfl,word,_⟩ := StatementAudit.Bindings.var_shape (site.input ok).generated
  obtain ⟨items,code⟩ := entries (v := true) ok (site.child (.tail _ (.head _))) (1::path)
  exact ⟨items,DeclarationAudit.compile_var word code⟩

theorem regular (shape : Head kind x) (normal : disposing kind = false)
    (parts : Entries r opts (ModuleBody.cfg r) (1::path) false (.production .BindingList us σ ys) items)
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [x,.production .BindingList us σ ys,.terminal semi]) = .ok ()) :
    let decl := Node.production .LexicalDeclaration ts ρ [x,.production .BindingList us σ ys,.terminal semi]
    boundNames decl = .ok (names items) ∧
      DeclarationAudit.compile r opts (ModuleBody.cfg r) path decl =
        .ok (.body (lexicalBody true kind items)) := by
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have same : DeclarationAudit.tree kind ts ρ ρ x list semi = decl := by
    cases kind <;> first | rfl | contradiction
  have good := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) (r := r) (opts := opts) (cfg := ModuleBody.cfg r) shape parts.attributes
  rw [same] at good
  have checked : DeclarationAudit.localCheck r opts (ModuleBody.cfg r) decl = .ok () := valid
  rw [checked] at good
  have pass : DeclarationAudit.accepted kind items = true := by
    split at good <;> first | assumption | contradiction
  have indexed : Entries r opts (ModuleBody.cfg r) (DeclarationAudit.listPath kind path)
      false list items := by rw [DeclarationAudit.listPath,normal];exact parts
  have run := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape indexed
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape parts.attributes).1
  rw [same] at bound
  rw [same,pass] at run
  exact ⟨bound,run⟩

theorem lexical (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Site r opts n top (.production .LexicalDeclaration ts ρ xs)) (path : List Nat) :
    ∃ kind items, boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items) ∧
      DeclarationAudit.compile r opts (ModuleBody.cfg r) path (.production .LexicalDeclaration ts ρ xs) =
        .ok (.body (lexicalBody true kind items)) := by
  obtain ⟨_,pos⟩ := site.origin.trans site.here
  have valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok () :=
    (module_at ok pos).statement
  have p := (site.input ok).generated
  cases usingDecl : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) with
  | false =>
    obtain ⟨_,_,_,_,_,_,rfl,normal,shape,_⟩ := StatementAudit.Bindings.lexical_shape p usingDecl
    obtain ⟨_,parts⟩ := entries (v := false) ok (site.child (.tail _ (.head _))) (1::path)
    exact ⟨_,_,regular shape normal parts valid⟩
  | true =>
    obtain ⟨_,_,_,_,rfl,kind,_,_,_,_,_,rfl,rfl,present,shape,_⟩ :=
      StatementAudit.Blocks.Resource.form p valid usingDecl
    obtain ⟨_,parts⟩ := entries (v := false) ok
      ((site.child (.head _)).child (.tail _ (.head _))) (1::0::path)
    exact ⟨kind,_,StatementAudit.Blocks.Resource.translate shape present parts valid⟩

end Ecma262.Runtime.ModuleCoverage.Bindings

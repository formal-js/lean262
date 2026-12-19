module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic.Translation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (disposing productionNT Head lexicalBody Entries names listPath)
open StaticSeries (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {root x : Node} {ts us vs semi : Grammar.Stream} {ρ σ τ : Env}
    {xs ys : List Node} {path : List Nat} {tail : Bool}
    {k : Declarations.Kind} {items : BindingList}

/-- The local guard and the actual entries determine both the code
and all bound names, including those of nested binding patterns. -/
private theorem build (shape : Head k x)
    (parts : Entries ctx.realm ctx.opts ctx.cfg (listPath k path) false
      (.production .BindingList us σ ys) items)
    (eq : DeclarationAudit.tree k ts ρ τ x (.production .BindingList us σ ys) semi =
        Node.production .LexicalDeclaration ts ρ xs)
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok ()) :
    boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items) ∧
      compile ctx.realm ctx.opts (.production .LexicalDeclaration ts ρ xs) path ctx.cfg false =
        .ok (.body (lexicalBody ctx.cfg.strict k items)) := by
  have guard := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (nested := τ)
    (semi := semi) (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) shape parts.attributes
  rw [eq] at guard
  have passed : DeclarationAudit.localCheck ctx.realm ctx.opts ctx.cfg
      (.production .LexicalDeclaration ts ρ xs) = .ok () := valid
  rw [passed] at guard
  have good : DeclarationAudit.accepted k items = true := by
    split at guard <;> first | assumption | contradiction
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := τ)
    (semi := semi) shape parts.attributes).1
  have code := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := τ)
    (semi := semi) shape parts
  rw [eq] at bound
  rw [eq,good] at code
  exact ⟨bound,code⟩

/-- In a resource header the lexical and inner using productions have
separate recorded spans. Their compiler paths also differ by a zero. -/
private theorem using_form (shape : Head k x) (on : disposing k = true)
    (s : Site ctx root (.production .LexicalDeclaration ts ρ
      [.production (productionNT k) vs τ [x,.production .BindingList us σ ys,.terminal semi]]))
    (checked : StaticSeries.Checked root) (path : List Nat) :
    ∃ items, boundNames (.production .LexicalDeclaration ts ρ
      [.production (productionNT k) vs τ [x,.production .BindingList us σ ys,.terminal semi]]) =
        .ok (names items) ∧
      compile ctx.realm ctx.opts (.production .LexicalDeclaration ts ρ
        [.production (productionNT k) vs τ [x,.production .BindingList us σ ys,.terminal semi]])
        path ctx.cfg false = .ok (.body (lexicalBody ctx.cfg.strict k items)) := by
  have decl := s.child (by decide) (.head _)
  have mem : productionNT k ∈ StaticSeries.levels := by cases k <;> decide
  obtain ⟨items,parts,_⟩ := StaticSeries.entries (v := false)
    (decl.child mem (.tail _ (.head _))) (1::0::path)
  have valid := checked s.here
  have pass : StatementErrors.checkLexical
      (DeclarationAudit.inner k vs τ x (.production .BindingList us σ ys) semi) = .ok () := by
    cases k <;> first | contradiction | exact valid
  rw [DeclarationAudit.check_lexical shape parts.attributes] at pass
  have good : DeclarationAudit.accepted k items = true := by
    split at pass <;> first | assumption | contradiction
  have indexed : Entries ctx.realm ctx.opts ctx.cfg (listPath k path) false
      (.production .BindingList us σ ys) items := by
    rw [listPath,on]
    exact parts
  have code := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := τ)
    (semi := semi) shape indexed
  rw [good] at code
  have names := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := τ)
    (semi := semi) shape parts.attributes).1
  exact ⟨items,by cases k <;> first | contradiction | exact names,
    by cases k <;> first | contradiction | exact code⟩

theorem lexical (s : Site ctx root (.production .LexicalDeclaration ts ρ xs))
    (checked : StaticSeries.Checked root)
    (allowed : (!StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) ||
      resource xs) = true) (path : List Nat) :
    ∃ kind items, boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items) ∧
      compile ctx.realm ctx.opts (.production .LexicalDeclaration ts ρ xs) path ctx.cfg false =
        .ok (.body (lexicalBody ctx.cfg.strict kind items)) := by
  rcases Bool.or_eq_true_iff.mp allowed with normal|resourceForm
  · obtain ⟨kind,x,us,σ,ys,semi,rfl,off,shape,_⟩ :=
      StatementAudit.Bindings.lexical_shape s.input.generated (by simpa using normal)
    obtain ⟨items,parts,_⟩ := StaticSeries.entries (v := false)
      (s.child (by decide) (.tail _ (.head _))) (1::path)
    have indexed : Entries ctx.realm ctx.opts ctx.cfg (listPath kind path) false
        (.production .BindingList us σ ys) items := by
      rw [listPath,off]; exact parts
    exact ⟨kind,items,build (τ := ρ) (semi := semi) (ctx := ctx) shape indexed
      (by cases kind <;> first | rfl | contradiction) (checked s.here)⟩
  · unfold resource at resourceForm
    split at resourceForm
    · obtain ⟨kind,rfl,shape,on⟩ := StaticSeries.Resources.keyword resourceForm
      exact ⟨kind,using_form shape on s checked path⟩
    · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic

module

public import Ecma262.Runtime.StatementAudit.BlocksMetadata
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Base
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Entries

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar ScriptSyntax LoopAudit
open StatementAudit (compile_wrapper Matches)
open StatementAudit.Bindings (variable_matches lexical_matches var_shape lexical_shape)
open DeclarationAudit (Entries lexicalBody)
open Classes.StaticBlocks (Closed)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x : Node} {k : NT} {ts a b : Stream}
    {ρ τ υ : Env} {xs : List Node} {path : List Nat} {tail : Bool}

def Checked (root : Node) :=
  ∀ {ts ρ xs}, Within root (.production .LexicalDeclaration ts ρ xs) →
    StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok ()

/-- Binding metadata is retained alongside the exact executable initializer
list. The action associated with a pattern performs its own destructuring. -/
inductive Action (ctx : Context) : ScriptBody → Prop
  | var (items : BindingList) : Action ctx (variables ctx.cfg.strict items)
  | lex (kind : Declarations.Kind) (items : BindingList)
      (normal : DeclarationAudit.disposing kind = false)
      (good : DeclarationAudit.accepted kind items = true) :
      Action ctx (lexicalBody ctx.cfg.strict kind items)

structure Declaration (ctx : Context) (x : Node) (path : List Nat) (tail : Bool)
    (p : ScriptBody) : Prop where
  action : Action ctx p
  compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p)
  names : Matches x [p]
  labels : Closed x
  normal : StatementAudit.Blocks.Normal x [p]

theorem variable_decl (s : Site ctx root (.production .VariableStatement ts ρ xs))
    (path : List Nat) (tail : Bool) :
    ∃ p, Declaration ctx (.production .StatementListItem a τ [.production .Statement b υ
      [.production .VariableStatement ts ρ xs]]) path tail p := by
  obtain ⟨first,us,σ,ys,semi,rfl,word,_⟩ := var_shape s.input.generated
  obtain ⟨items,done,scope⟩ := entries (v := true)
    (s.child (by decide) (.tail _ (.head _))) (1::0::0::path)
  refine ⟨_,.var items,?_,variable_matches scope,fun _ _ => rfl,StatementAudit.Blocks.variable_normal scope⟩
  rw [compile_wrapper (nt := .StatementListItem) (by decide),
    compile_wrapper (nt := .Statement) (by decide)]
  have result := (DeclarationAudit.compile_var (span := ts) (ρ := ρ) (semi := semi) word done).2
  cases tail <;> exact result

theorem lexical_decl (s : Site ctx root (.production .LexicalDeclaration ts ρ xs))
    (checked : Checked root)
    (no : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) = false)
    (path : List Nat) (tail : Bool) :
    ∃ p, Declaration ctx (.production .StatementListItem a τ [.production .Declaration b υ
      [.production .LexicalDeclaration ts ρ xs]]) path tail p := by
  obtain ⟨kind,x,us,σ,ys,semi,rfl,normal,shape,_⟩ := lexical_shape s.input.generated no
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  obtain ⟨items,done,_⟩ := entries (v := false)
    (s.child (by decide) (.tail _ (.head _))) (1::0::0::path)
  have same : DeclarationAudit.tree kind ts ρ ρ x list semi = decl := by
    cases kind <;> first | rfl | contradiction
  have guard := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (semi := semi) (nested := ρ)
    (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) shape done.attributes
  change DeclarationAudit.localCheck _ _ _ (DeclarationAudit.tree kind ts ρ ρ x list semi) = _ at guard
  rw [same] at guard
  have good : DeclarationAudit.accepted kind items = true := by
    have pass : DeclarationAudit.localCheck ctx.realm ctx.opts ctx.cfg decl = .ok () := checked s.here
    rw [pass] at guard
    split at guard <;> first | assumption | contradiction
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape done.attributes).1
  rw [same] at bound
  refine ⟨_,.lex kind items normal good,?_,lexical_matches bound,fun _ _ => rfl,StatementAudit.Blocks.lexical_normal bound⟩
  rw [compile_wrapper (nt := .StatementListItem) (by decide),
    compile_wrapper (nt := .Declaration) (by decide)]
  have indexed : Entries ctx.realm ctx.opts ctx.cfg (DeclarationAudit.listPath kind (0::0::path))
      false list items := by
    rw [DeclarationAudit.listPath,normal]; exact done
  have result := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape indexed
  rw [good,same] at result
  exact result

theorem declarations (s : ParameterOperands.Supply ctx root) (pos : Within root x)
    (valid : Valid ctx x) (checked : Checked root)
    (test : declaration x = true) (path : List Nat) (tail : Bool) :
    ∃ p, Declaration ctx x path tail p := by
  have site : Site ctx root x := ⟨s,pos,valid⟩
  unfold declaration at test
  split at test
  · exact variable_decl ((site.child (by decide) (.head _)).child (by decide) (.head _)) path tail
  · exact lexical_decl ((site.child (by decide) (.head _)).child (by decide) (.head _))
      checked (by simpa using test) path tail
  · contradiction

theorem declaration_item (s : ParameterOperands.Supply ctx root) (pos : Within root x)
    (valid : Valid ctx x) (checked : Checked root)
    (test : declaration x = true) (path : List Nat) (tail : Bool) :
    ∃ p : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧
      Matches x [p] ∧ p.freeBreak = false ∧ p.freeContinue = false ∧ p.usingDecl = false := by
  obtain ⟨p,h⟩ := declarations s pos valid checked test path tail
  refine ⟨p,h.compiled,h.names,?_⟩
  cases h.action with
  | var => exact ⟨rfl,rfl,rfl⟩
  | lex _ _ normal _ => exact ⟨rfl,rfl,normal⟩

end Ecma262.Runtime.ExpressionCoverage.StaticSeries

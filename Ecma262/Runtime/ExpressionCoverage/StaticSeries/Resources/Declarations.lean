module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Declarations

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
open Grammar ScriptSyntax LoopAudit
open StatementAudit (compile_wrapper Matches)
open DeclarationAudit (Head disposing productionNT lexicalBody inner usingWord awaitWord)
open Classes.StaticBlocks (Closed)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {root x : Node} {k : Declarations.Kind} {ts a b u v semi : Stream}
    {ρ τ υ σ ν : Env} {xs : List Node} {path : List Nat} {tail : Bool}

/-- The second alternative is the supplemental production, with the
two keywords retained. An unrefined cover never satisfies this test. -/
def head : NT → Node → Bool
  | .UsingDeclaration,.terminal kw => spelling kw == usingWord
  | .AwaitUsingDeclaration,.production .AwaitUsingDeclarationHead _ _ [.terminal w,.terminal kw] =>
    spelling w == awaitWord && spelling kw == usingWord
  | _,_ => false

def resource : Node → Bool
  | .production .StatementListItem _ _ [.production .Declaration _ _
      [.production .LexicalDeclaration _ _ [.production nt _ _
        [first,.production .BindingList ..,.terminal _]]]] => head nt first
  | _ => false

def declaration (x : Node) := StaticSeries.declaration x || resource x

theorem keyword (test : head nt x = true) :
    ∃ kind, nt = productionNT kind ∧ Head kind x ∧ disposing kind = true := by
  unfold head at test
  split at test
  · exact ⟨.resource,rfl,.resource (beq_iff_eq.mp test),rfl⟩
  · obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨.asyncResource,rfl,.asyncResource (beq_iff_eq.mp first) (beq_iff_eq.mp last),rfl⟩
  · contradiction

structure Disposable (ctx : Context) (x : Node) (path : List Nat) (tail : Bool)
    (p : ScriptBody) : Prop where
  origin : ∃ ts ρ xs, x = .production .StatementListItem ts ρ xs
  action : ∃ kind items, disposing kind = true ∧ DeclarationAudit.accepted kind items = true ∧
    p = lexicalBody ctx.cfg.strict kind items
  compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p)
  names : Matches x [p]
  labels : Closed x
  barrier : Tail.containsUsing x = true
  normal : StatementAudit.Blocks.Normal x [p]

/-- The outer LexicalDeclaration and inner UsingDeclaration can have
distinct span and argument records. No source-path equality is assumed. -/
theorem using_decl (shape : Head k x) (on : disposing k = true)
    (s : Site ctx root (.production .LexicalDeclaration ts ρ
      [inner k u σ x (.production .BindingList v ν xs) semi]))
    (checked : Checked root) (path : List Nat) (tail : Bool) :
    ∃ p, Disposable ctx (.production .StatementListItem a τ [.production .Declaration b υ
      [.production .LexicalDeclaration ts ρ [inner k u σ x (.production .BindingList v ν xs) semi]]])
      path tail p := by
  have decl := s.child (by decide) (.head _)
  have mem : productionNT k ∈ levels := by cases k <;> decide
  have site := decl.child mem (.tail _ (.head _))
  obtain ⟨items,parts,_⟩ := entries (v := false) site (1::0::0::0::path)
  have valid := DeclarationAudit.check_lexical (span := u) (ρ := σ) (semi := semi)
    shape parts.attributes
  have good : DeclarationAudit.accepted k items = true := by
    have pass : StatementErrors.checkLexical
        (inner k u σ x (.production .BindingList v ν xs) semi) = .ok () := by
      have guard := checked s.here
      cases k <;> first | contradiction | exact guard
    rw [valid] at pass
    split at pass <;> first | assumption | contradiction
  have indexed : DeclarationAudit.Entries ctx.realm ctx.opts ctx.cfg
      (DeclarationAudit.listPath k (0::0::path)) false (.production .BindingList v ν xs) items := by
    rw [DeclarationAudit.listPath,on]
    exact parts
  have run := DeclarationAudit.compile_lexical (span := u) (ρ := ρ) (nested := σ)
    (semi := semi) shape indexed
  rw [good] at run
  have bound := (DeclarationAudit.lexical_names (span := u) (ρ := ρ) (nested := σ)
    (semi := semi) shape parts.attributes).1
  refine ⟨_,⟨_,_,_,rfl⟩,⟨k,items,on,good,rfl⟩,?_,?_,fun _ _ => rfl,?_,?_⟩
  · rw [compile_wrapper (nt := .StatementListItem) (by decide),
      compile_wrapper (nt := .Declaration) (by decide)]
    cases k <;> first | contradiction | exact run
  · apply StatementAudit.Bindings.lexical_matches
    cases k <;> first | contradiction | exact bound
  · cases k <;> first | contradiction | rfl
  · apply StatementAudit.Blocks.lexical_normal
    cases k <;> first | contradiction | exact bound

theorem disposable (s : ParameterOperands.Supply ctx root) (pos : Within root x)
    (valid : Valid ctx x) (checked : Checked root)
    (test : resource x = true) (path : List Nat) (tail : Bool) :
    ∃ p, Disposable ctx x path tail p := by
  have site : Site ctx root x := ⟨s,pos,valid⟩
  unfold resource at test
  split at test
  · obtain ⟨kind,rfl,shape,on⟩ := keyword test
    exact using_decl shape on ((site.child (by decide) (.head _)).child (by decide) (.head _))
      checked path tail
  · contradiction

theorem declaration_item (s : ParameterOperands.Supply ctx root) (pos : Within root x)
    (valid : Valid ctx x) (checked : Checked root)
    (test : declaration x = true) (path : List Nat) (tail : Bool) :
    ∃ p : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧
      Matches x [p] ∧ p.freeBreak = false ∧ p.freeContinue = false := by
  rcases Bool.or_eq_true_iff.mp test with old|added
  · obtain ⟨_,done,names,b,c,_⟩ := StaticSeries.declaration_item s pos valid checked old path tail
    exact ⟨_,done,names,b,c⟩
  · obtain ⟨_,proof⟩ := disposable s pos valid checked added path tail
    refine ⟨_,proof.compiled,proof.names,?_⟩
    obtain ⟨_,_,_,_,rfl⟩ := proof.action
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources

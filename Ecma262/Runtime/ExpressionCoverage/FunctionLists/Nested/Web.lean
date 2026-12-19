module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.ClassItem
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Web.Conditional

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

theorem functionLeaf {ts : Stream} {ρ : Env} {xs : List Node}
    (s : Directive.Supply ctx root) (p : Site ctx root) (ih : Induction root)
    (pos : Within root (.production .FunctionDeclaration ts ρ xs))
    (valid : Valid ctx (.production .FunctionDeclaration ts ρ xs))
    (head : header (.production .FunctionDeclaration ts ρ xs) = true)
    (below : walk (.production .FunctionDeclaration ts ρ xs) = true) (path : List Nat) (tail : Bool) :
    ∃ id b, boundNames (.production .FunctionDeclaration ts ρ xs) = .ok [id] ∧
      compile ctx.realm ctx.opts (.production .FunctionDeclaration ts ρ xs) path ctx.cfg tail =
        .ok (.body b) ∧ b.lexical = [] ∧ (∃ create, b.variables = [.function id create]) ∧
      b.freeBreak = false ∧ b.freeContinue = false ∧ b.usingDecl = false ∧ b.blockScope = none := by
  obtain ⟨d,eq,good⟩ := form (s.grammar pos) head
  rw [eq] at head below valid pos
  have atLeaf := p.down pos
  have leafSupply := supply_down s pos
  obtain ⟨names,shape⟩ := header_form d head below
  obtain ⟨id,staticInfo⟩ := static atLeaf names
  have inside : Directive.Supply (inner ctx d) d.body → Valid (inner ctx d) d.body →
      Supplied (inner ctx d) accepts d.body := by
    intro supply _ y loc v test
    have smaller := Nat.lt_of_le_of_lt loc.le (pos.child (FunctionBody.Declaration.member d)).smaller
    exact ih y smaller (supply_down supply loc) ((inner_body atLeaf).down loc) v test
  obtain ⟨program,data⟩ := inputs (path := path) leafSupply valid atLeaf good staticInfo inside shape
  obtain ⟨lx,vars,br,ct,no⟩ := d.output_fields ctx.cfg path id
  rw [eq]
  exact ⟨id,_,staticInfo.bound,Hoistable.compile good staticInfo data tail,lx,vars,br,ct,no,
    by unfold Hoistable.Form.output; cases d.generator <;> rfl⟩

theorem functionArm (s : Directive.Supply ctx root) (p : Site ctx root)
    (every : checked root = true) (ih : Induction root) : Flow.Web.Functions ctx root eligible := by
  intro ts ρ xs pos valid extra legal allow path tail
  have head : header (.production .FunctionDeclaration ts ρ xs) = true := extra
  have below : walk (.production .FunctionDeclaration ts ρ xs) = true := by
    rw [equation]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,at_decl pos every extra⟩
  obtain ⟨_,_,_,run,_,⟨_,vars⟩,br,ct,_⟩ := functionLeaf s p ih pos valid head below path (tail && false)
  exact Flow.Web.synthetic legal run vars br ct

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

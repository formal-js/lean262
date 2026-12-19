module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Source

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
open Hoistable (Form)
open FunctionBody.Declaration (bodyKind member)

def inner (ctx : Context) (d : Form) : Context := {ctx with cfg := d.inner ctx.cfg}

theorem inner_off (off : hasUseStrictDirective d.body = false) : inner ctx d = ctx := by
  simp [inner,Form.inner,off]

theorem inner_on (on : hasUseStrictDirective d.body = true) :
    inner ctx d = Classes.strict ctx := by simp [inner,Form.inner,on,Classes.strict]

theorem entered (mem : x ∈ d.node.children)
    (code : x.symbol.any (functionCode d.kind) = true)
    (on : hasUseStrictDirective d.body = true) : Directive.Enters d.node x := by
  apply Directive.enters_child mem
  have used : d.node.children.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = true := by
    refine List.any_eq_true.mpr ⟨d.body,member d,Bool.and_eq_true_iff.mpr ⟨?_,on⟩⟩
    unfold Form.body
    cases d.async <;> cases d.generator <;> rfl
  change (match some d.kind,x.symbol with
    | some nt,some k => functionCode nt k && _
    | _,_ => false) = true
  cases h : x.symbol <;> rw [h] at code
  · contradiction
  · exact Bool.and_eq_true_iff.mpr ⟨code,used⟩

private theorem inner_site (p : Site ctx d.node) (mem : x ∈ d.node.children)
    (code : x.symbol.any (functionCode d.kind) = true) : Site (inner ctx d) x := by
  cases on : hasUseStrictDirective d.body with
  | false => rw [inner_off on]; exact p.down (child mem).position
  | true => rw [inner_on on]; exact p.enter (entered mem code on)

theorem inner_name (p : Site ctx d.node) : Site (inner ctx d) d.name := by
  apply inner_site p (by simp [Form.node,Node.children,Form.args])
  unfold Form.kind Hoistable.goal
  cases d.async <;> cases d.generator <;> rfl

theorem inner_parameters (p : Site ctx d.node) : Site (inner ctx d) d.parameters := by
  apply inner_site p (by simp [Form.node,Node.children,Form.args])
  unfold Form.kind Hoistable.goal
  cases d.async <;> cases d.generator <;> rfl

theorem inner_body (p : Site ctx d.node) : Site (inner ctx d) d.body := by
  apply inner_site p (member d)
  unfold Form.kind Hoistable.goal Form.body
  cases d.async <;> cases d.generator <;> rfl

theorem block_position (d : Form) : Within d.body d.block := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  all_goals first | exact ⟨[],rfl⟩ | exact ⟨[0],rfl⟩

theorem scope (p : Site ctx d.block) : checkScope d.block = .ok () := by
  obtain ⟨entry,_,n,_,ok,found,_,_⟩ := p
  have checked := ok.checks
  have complete := ok.complete
  unfold checkTreeMode at checked
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at checked
  obtain ⟨q,query⟩ := Classes.mode_at found (entry.origin.initial n) false
  exact checked_at checked.2.2 found query

theorem static (p : Site ctx d.node) (names : Pass (boundNames d.node)) :
    ∃ id, Hoistable.Static ctx.cfg d id := by
  rw [d.bound] at names
  obtain ⟨id,bound,dec,valid⟩ := (inner_name p).identifier names
  have loc := (inner_body p).down (block_position d)
  refine ⟨id,d.bound.trans bound,dec,?_,?_,?_,?_⟩
  · apply Weak.identifier _ valid
    change (inner ctx d).cfg.strict ≤ ((inner ctx d).cfg.strict || (inner ctx d).cfg.moduleGoal)
    cases (inner ctx d).cfg.strict <;> simp
  · apply p.checked <;> unfold Form.node Form.kind Hoistable.goal <;>
      cases d.async <;> cases d.generator <;> simp [Node.symbol,GeneratorDefinitionAudit.Kind.goal]
  · rw [Hoistable.body_scope]; exact scope loc
  · rw [Hoistable.body_labels]; exact loc.cert.labels (.self _) (.inl rfl)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

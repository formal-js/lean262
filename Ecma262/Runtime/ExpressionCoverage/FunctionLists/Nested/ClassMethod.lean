module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Methods.Children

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
open ExpressionCoverage.Classes (strict)
open MethodDefinitionAudit
variable {k : MethodDefinitionAudit.Kind} {core : Node} {p : Parts}

theorem peel (h : walk x = true) (no : x.symbol ≠ some .StatementListItem) :
    memberCheck x = true ∧ ∀ y ∈ x.children, walk y = true := by
  have skip : ¬itemTag x = true := fun yes => no (beq_iff_eq.mp yes)
  rw [equation,ite_eq_right skip,Bool.and_eq_true,List.all_eq_true] at h
  exact h

private theorem methodShape (h : walk x = true) (d : Definition k x core p) :
    methodBody x = true := by
  apply (methodBody_iff d).mpr
  have shape := (peel h (by cases d <;> rename_i _ l <;> cases l <;> simp [Node.symbol])).1
  have present : walk core = true := by
    cases d
    · exact h
    · exact sub h (by decide) (.head _)
  have code := (peel present (by cases d.layout <;> simp [Node.symbol])).2 _ (ObjectMethods.Returns.member d.layout)
  apply lift_body code
  cases d <;> rename_i nest layout <;> cases layout <;> first | contradiction | exact shape

private theorem methodParameters {nt : NT} (site : Site ctx (f.node nt))
    (layout : ParameterAudit.Layout nt f)
    (tag : nt = .UniqueFormalParameters ∨ nt = .PropertySetParameterList)
    (bound : Pass (boundNames (f.node nt)))
    (more : Hoistable.operands ctx.realm ctx.opts ctx.cfg path (f.node nt)) :
    ParameterAudit.inputs ctx.realm ctx.opts ctx.cfg path (f.node nt) := by
  rcases tag with rfl|rfl
  · cases layout with
    | unique params => exact ⟨(site.down ⟨[0],rfl⟩).parameters params (by decide) bound more.1,trivial⟩
  · cases layout with
    | setter arg => exact ⟨(site.down ⟨[0],rfl⟩).parameters arg (by decide) bound more.1,trivial⟩

theorem classMethod (site : Site (strict ctx) x) (s : Directive.Supply (strict ctx) x)
    (input : Input (strict ctx) .MethodDefinition x) (h : walk x = true)
    (ready : Supplied (strict ctx) accepts x) : Objects.Method (strict ctx) x := by
  intro k core p d ops address
  have check : checkFunction (strict ctx).cfg core = .ok () := by
    apply (site.down (ObjectMethods.core_position (.self _) d)).checked <;>
      cases d.layout <;> simp [Node.symbol]
  have direct : ObjectMethods.Children (strict ctx) x := by
    obtain ⟨_,_,_,_,ok,found,_,_⟩ := site
    exact methods_using input s ok ⟨_,found⟩
      ⟨_,_,_,_,ok,found,by assumption,by assumption⟩ (methodShape h d) ready fun _ on z loc =>
        ready z (on.within.trans loc)
  refine direct.code _ _ _ d ops address check ?_
  have more := direct.parameters k core p d ops address
  by_cases g : k = .getter
  · subst k
    cases d.layout
    trivial
  · have pos := ObjectMethods.parameter_position (ObjectMethods.core_position (.self _) d) d.layout g
    have eq : p.inner (strict ctx).cfg k = (strict ctx).cfg := p.inner_of_strict k rfl
    rw [eq] at more ⊢
    exact methodParameters (site.down pos) ops.2 (by cases k <;> first | contradiction | decide)
      (ObjectMethods.names d.layout g check) more

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

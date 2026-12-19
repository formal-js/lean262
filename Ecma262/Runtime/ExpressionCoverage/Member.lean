module

public import Ecma262.Runtime.ExpressionCoverage.Member.Special

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Member
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs ys : List Node}
    {ts us a b d w : Grammar.Stream} {ρ σ : Env} {t : Token} {path : List Nat} {tail : Bool}
    {e f : Syntax.Expr}

theorem primary (arg : Typed ctx (.production .PrimaryExpression us σ ys)) :
    Typed ctx (.production .MemberExpression ts ρ [.production .PrimaryExpression us σ ys]) := by
  intro path tail
  obtain ⟨e,h,md⟩ := arg (0::path) tail
  exact ⟨e,single_member h,md.target,md.deletion,md.identifier⟩

theorem memberExpression (p : Input ctx .MemberExpression (.production .MemberExpression ts ρ xs))
    (children : Ready ctx (.production .MemberExpression ts ρ xs)) :
    Typed ctx (.production .MemberExpression ts ρ xs) := by
  obtain ⟨row,m,h,tags⟩ := grammar p (by decide)
  change row ∈ [_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases h with | call sub h =>
    cases h
    exact primary (children.typed p.valid (.head _) (by decide) sub)
  · cases h with | call obj h =>
    cases h with | word opening h =>
    cases h with | call key h =>
    cases h with | word closing h =>
    cases h
    exact computed opening closing (children.typed p.valid (.head _) (by decide) obj)
      (children.typed p.valid (.tail _ (.tail _ (.head _))) (by decide) key)
  · cases h with | call obj h =>
    cases h with | word dot h =>
    cases h with | token h =>
    cases h
    exact publicAccess dot (children.typed p.valid (.head _) (by decide) obj)
      (valid_child p.valid (by decide) (.tail _ (.tail _ (.head _))))
  · cases h with | call obj h =>
    cases h with | call lit h =>
    cases h
    refine tagged (children.typed p.valid (.head _) (by decide) obj)
      (children.template _ _ _ (.tail _ (.head _)) ?_
        (operand p.valid (.tail _ (.head _)) lit))
    have eq := (SourceAgreement.Localization.Tag.call.inj (List.cons.inj (List.cons.inj tags).2).1).2
    cases eq; rfl
  · cases h with | call sub h =>
    cases h
    have arg := operand p.valid (.head _) sub
    exact super_as_member (superProperty arg (children.superKey _ (.head _) arg))
  · cases h with | call sub h =>
    cases h
    exact meta_as_member (children.typed p.valid (.head _) (by decide) sub)
  · cases h with | word kw h =>
    cases h with | call obj h =>
    cases h with | call args h =>
    cases h
    exact construct kw (children.typed p.valid (.tail _ (.head _)) (by decide) obj)
      (children.args _ (.tail _ (.tail _ (.head _)))
        (operand p.valid (.tail _ (.tail _ (.head _))) args))
  · cases h with | call obj h =>
    cases h with | word dot h =>
    cases h with | token h =>
    cases h
    exact privateAccess dot (children.typed p.valid (.head _) (by decide) obj)
      (valid_child p.valid (by decide) (.tail _ (.tail _ (.head _))))

/-- Grammar-to-compiler coverage for member expressions and the two
meta-properties. SuperProperty is handled by superProperty at the
unique grammar site where it can occur. -/
theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact memberExpression p children
  · obtain ⟨row,m,h,_⟩ := grammar p (by decide)
    change row ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · cases h with | call sub h =>
      cases h
      exact metaProperty (.inl rfl) (children.expr _ (.head _) .NewTarget (by decide)
        ⟨sub,valid_child p.valid (by decide) (.head _)⟩)
    · cases h with | call sub h =>
      cases h
      exact metaProperty (.inr rfl) (children.expr _ (.head _) .ImportMeta (by decide)
        ⟨sub,valid_child p.valid (by decide) (.head _)⟩)
  · obtain ⟨row,m,h,_⟩ := grammar p (by decide)
    change row ∈ [_] at m
    obtain rfl := List.mem_singleton.mp m
    cases h with | word _ h =>
    cases h with | word _ h =>
    cases h with | word _ h =>
    cases h
    exact newTarget ctx
  · obtain ⟨row,m,h,_⟩ := grammar p (by decide)
    change row ∈ [_] at m
    obtain rfl := List.mem_singleton.mp m
    cases h with | word _ h =>
    cases h with | word _ h =>
    cases h with | word _ h =>
    cases h
    exact importMeta p.valid.here.1

end Ecma262.Runtime.ExpressionCoverage.Member

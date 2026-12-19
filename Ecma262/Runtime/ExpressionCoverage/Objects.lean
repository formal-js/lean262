module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsEntries

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Objects
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)
open ObjectLiteralAudit (Origin Entry SourceList symbols Build namePart itemPart listPart)
open LiteralObjects

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {k j : NT} {x y z top : Node} {xs ys : List Node}
    {ts us a b w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    {d : IR.Property} {ds : List IR.Property} {name : IR.PropName}

open LiteralObjects.Names (Aligned duplicate_agreement)
open ObjectLiteralAudit (result)

/-- The list matched by the compiler uses the same property boundaries
as the early-error traversal. Nested objects in a key or value stay
outside this object's duplicate-prototype test. -/
theorem assembled (p : Input ctx .ObjectLiteral x) (ready : Ready ctx x)
    (path : List Nat) (tail : Bool) :
    ∃ ds, Aligned (propertyDefinitionNodes x) ds ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail = result ds := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | word left rest =>
      cases rest with
      | word right last =>
        cases last
        exact ⟨[],.nil,two (by decide) (word left) (word right) .empty⟩
  · cases h with
    | word left rest =>
      cases rest with
      | call items rest =>
        cases rest with
        | word right last =>
          cases last
          have input := sub p (by decide) (.tail _ (.head _)) items
          obtain ⟨_,compiled,source⟩ := entries input
            (ExpressionCoverage.child (.tail _ (.head _))).position ready (1::path)
          refine ⟨_,?_,three (by decide) (word left) compiled (word right) .object⟩
          change Aligned (propertyDefinitionNodes _ ++ []) _
          rw [List.append_nil]
          exact source.correct
  · cases h with
    | word left rest =>
      cases rest with
      | call items rest =>
        cases rest with
        | word comma rest =>
          cases rest with
          | word right last =>
            cases last
            have input := sub p (by decide) (.tail _ (.head _)) items
            obtain ⟨_,compiled,source⟩ := entries input
              (ExpressionCoverage.child (.tail _ (.head _))).position ready (1::path)
            refine ⟨_,?_,four (by decide) (word left) compiled (word comma) (word right) .comma⟩
            change Aligned (propertyDefinitionNodes _ ++ []) _
            rw [List.append_nil]
            exact source.correct

theorem typed (p : Input ctx .ObjectLiteral x) (ready : Ready ctx x) : Typed ctx x := by
  intro path tail
  obtain ⟨ds,alignment,compiled⟩ := assembled p ready path tail
  have checked := p.valid.here.2
  obtain ⟨_,_,xs,rfl⟩ := p.shape
  rw [ExpressionErrors.checkPrimary,duplicate_agreement alignment] at checked
  unfold result at compiled
  split at checked
  · contradiction
  · rename_i good
    rw [ite_eq_right good] at compiled
    refine ⟨{code := .object ds false},compiled,?_⟩
    rcases xs with _|⟨_,_|⟨_,_⟩⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem ready_without_methods (none : x.contains .MethodDefinition = false)
    (expr : ∀ y, Below x y → Input ctx .AssignmentExpression y → Typed ctx y) :
    Ready ctx x := by
  refine ⟨expr,?_⟩
  intro y pos p
  obtain ⟨_,_,_,rfl⟩ := p.shape
  have seen := pos.position.contains (k := .MethodDefinition) rfl
  rw [none] at seen
  contradiction

theorem shorthand_only (p : Input ctx .ObjectLiteral x)
    (none : x.contains .MethodDefinition = false)
    (noValues : x.contains .AssignmentExpression = false) : Typed ctx x := by
  apply typed p (ready_without_methods none ?_)
  intro y pos input
  obtain ⟨_,_,_,rfl⟩ := input.shape
  have seen := pos.position.contains (k := .AssignmentExpression) rfl
  rw [noValues] at seen
  contradiction

end Ecma262.Runtime.ExpressionCoverage.Objects

module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsMethods
public import Ecma262.Runtime.ExpressionCoverage.Atoms.Identifier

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

/-- A typed property paired with its actual source. Retain the decoded
key for colon definitions. Only those definitions can set the prototype. -/
theorem entry (p : Input ctx .PropertyDefinition x) (pos : Within top x)
    (ready : Ready ctx top) (path : List Nat) :
    ∃ d, Gives ctx path x (itemPart d) ∧ Entry ctx.realm x d := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · cases h with
    | call identifier last =>
      cases last
      have input := sub p (by decide) (.head _) identifier
      obtain ⟨_,_,compiled⟩ := Atoms.identifier_program input
      exact ⟨_,one (by decide) (compiled _ _) .short,.short⟩
  · cases h with
    | call _ last =>
      cases last
      have bad := p.valid.here.2
      rw [ObjectLiteralAudit.cover_rejected] at bad
      contradiction
  · cases h with
    | call key rest =>
      cases rest with
      | word colon rest =>
        cases rest with
        | call expr last =>
          cases last
          have keyInput := sub p (by decide) (.head _) key
          have rhsInput := sub p (by decide) (.tail _ (.tail _ (.head _))) expr
          obtain ⟨_,name,origin⟩ := property keyInput (pos.child (.head _)).position ready (0::path)
          obtain ⟨_,rhs,_⟩ := ready.expr _ (pos.child (.tail _ (.tail _ (.head _)))) rhsInput (2::path) false
          exact ⟨_,three (by decide) name (word colon) rhs .pair,.pair origin⟩
  · cases h with
    | call method last =>
      cases last
      exact method_entry p pos method ready path
  · cases h with
    | word dots rest =>
      cases rest with
      | call expr last =>
        cases last
        have input := sub p (by decide) (.tail _ (.head _)) expr
        obtain ⟨_,rhs,_⟩ := ready.expr _ (pos.child (.tail _ (.head _))) input (1::path) false
        exact ⟨_,two (by decide) (word dots) rhs .spread,.spread⟩

theorem entries {x : Node} (p : Input ctx .PropertyDefinitionList x) (pos : Within top x)
    (ready : Ready ctx top) (path : List Nat) :
    ∃ ds, Gives ctx path x (listPart ds) ∧ SourceList ctx.realm x ds := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call item last =>
      cases last
      have input := sub p (by decide) (.head _) item
      obtain ⟨_,compiled,source⟩ := entry input (pos.child (.head _)).position ready (0::path)
      exact ⟨_,one (by decide) compiled .single,.single source⟩
  · cases h with
    | call prev rest =>
      cases rest with
      | word comma rest =>
        cases rest with
        | call item last =>
          cases last
          have left := sub p (by decide) (.head _) prev
          have right := sub p (by decide) (.tail _ (.tail _ (.head _))) item
          obtain ⟨_,prefixCode,first⟩ := entries left (pos.child (.head _)).position ready (0::path)
          obtain ⟨_,compiled,source⟩ := entry right (pos.child (.tail _ (.tail _ (.head _)))).position
            ready (2::path)
          exact ⟨_,three (by decide) prefixCode (word comma) compiled .snoc,.snoc first source⟩
termination_by sizeOf x
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.Objects

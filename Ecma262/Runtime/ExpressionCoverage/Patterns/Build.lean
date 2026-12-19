module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.DestructuringAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Patterns
open Grammar ASI StrictMode ScriptSyntax LoopAudit SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)
open DestructuringAudit (symbols piece)

set_option maxRecDepth 12288
set_option maxHeartbeats 2600000

variable {c : Config} {ctx : Context} {k j : NT} {x y : Node} {xs ys : List Node}
    {ts w : Grammar.Stream} {ρ : Env} {path : List Nat} {i : Nat}
    {part answer : PatternPiece} {parts : List PatternPiece}

abbrev Gives (ctx : Context) (path : List Nat) (x : Node) (v : Piece) :=
  compile ctx.realm ctx.opts x path ctx.cfg false = .ok v

/-- A child list at the compiler's actual starting index, with each
child's pattern piece converted through the compiler's representation. -/
def Pieces (ctx : Context) (path : List Nat) (i : Nat) (xs : List Node)
    (parts : List PatternPiece) :=
  DeclarationAudit.childrenAt ctx.realm ctx.opts ctx.cfg path i xs = .ok (parts.map piece)

theorem Pieces.nil : Pieces ctx path i [] [] := rfl

theorem Pieces.cons (head : Gives ctx (i::path) x (piece part))
    (tail : Pieces ctx path (i+1) xs parts) : Pieces ctx path i (x::xs) (part::parts) :=
  DeclarationAudit.children_cons head tail

theorem Pieces.word (text : spelling w = value) (tail : Pieces ctx path (i+1) xs parts) :
    Pieces ctx path i (.terminal w :: xs) (.part (.word value) :: parts) := by
  subst value
  exact .cons rfl tail

theorem valid (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ symbols) :
    validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web (.production k ts ρ xs) = true := by
  have mode_eq : mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict := by
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases ctx.cfg.strict <;> rfl
  have ok := v.here.1
  rw [mode_eq] at ok
  exact ok

theorem built (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ symbols)
    (parts : List PatternPiece) (kids : Pieces ctx path 0 xs parts)
    (ok : Destructuring.production ctx.cfg k parts = .ok answer) :
    Gives ctx path (.production k ts ρ xs) (.pattern answer) :=
  DestructuringAudit.compiled m parts
    (by simpa [Pieces,DestructuringAudit.children,DeclarationAudit.childrenAt,Bool.and_false] using kids)
    (valid v m) ok

theorem sub (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ .Initializer :: symbols)
    (mem : x ∈ xs) (generated : Retained ctx.grammar j x) : Input ctx j x := by
  refine ⟨generated,p.valid.child mem ?_⟩
  intro rest
  simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases ctx.cfg.strict <;> cases x <;> rfl

/-- All pattern productions except DestructuringAssignmentTarget have
ordinary row alignment. The exceptional row may be reparsed as a pattern. -/
theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ .Initializer :: symbols)
    (ordinary : k ≠ .DestructuringAssignmentTarget) :
    ∃ row ∈ rows ctx.grammar k, Row ctx.grammar row xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at m
    have syn : LexicalAudit.syntactic k := by
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,mem,fit⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project fit (StatementAudit.unchanged _) mask⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project fit below mask⟩
    | assignment _ _ context =>
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | simp [Supplemental.assignmentContext] at context
    | _ => contradiction

end Ecma262.Runtime.ExpressionCoverage.Patterns

module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Compiler
public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Returns

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Grammar SourceCode StrictMode AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x n y : Node} {src : Source} {path : List Nat}

def Simple (x : Node) : Prop :=
  ∀ y, Below x y → y.symbol = some .MethodDefinition → ObjectMethods.Returns.plain y = true

theorem class_mode (found : occurrence n path = some x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration)
    (outer pending : Bool) : atPath outer n path pending = some true := by
  induction path generalizing n outer pending with
  | nil =>
    cases found
    rcases tag with h|h <;> simp [atPath,mode,h]
  | cons i rest ih =>
    cases pos : n.children[i]? <;> simp [occurrence,pos] at found
    simp only [atPath,pos]
    exact ih found _ _

theorem method_site (loc : Within n x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration)
    (below : Below x y) :
    ∃ pos, occurrence n pos = some y ∧ atPath (scriptIsStrict n) n pos = some true := by
  obtain ⟨path,found⟩ := loc
  obtain ⟨suffix,inner⟩ := below.position
  exact ⟨_,occurrence_append found inner,
    strict_descendant (origin := .script) found inner (class_mode found tag _ _)⟩

theorem alignment (aligned : ctx.cfg =
    {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict}) :
    (strict ctx).cfg = {Entry.config .script (sourceFeatures (strict ctx).realm (strict ctx).opts)
      with strict := (strict ctx).cfg.strict} := by
  change {ctx.cfg with strict := true} =
    {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := true}
  rw [aligned]

/-- Strictness is recovered from the class occurrence, even when an
outer expression shares its text with a method in a different scope. -/
theorem ready (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (loc : Within n x)
    (tag : x.symbol = some .ClassExpression ∨ x.symbol = some .ClassDeclaration)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller (strict ctx) x) (methods : Simple x) : Ready (strict ctx) x := by
  intro y below p
  obtain ⟨pos,found,query⟩ := method_site loc tag below
  have key : y.symbol = some .MethodDefinition := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
  exact ObjectMethods.Returns.method p ok found query (alignment aligned)
    (fun _ sub => ih _ (below.position.below sub)) (methods _ below key)

theorem typed (p : Input ctx .ClassExpression x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (loc : Within n x)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller (strict ctx) x) (methods : Simple x)
    (noBlocks : x.contains .ClassStaticBlock = false) : Typed ctx x := by
  have tag : x.symbol = some .ClassExpression := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
  exact of_methods p (CheckedTree.of_accepted ok) loc ih (ready ok loc (.inl tag) aligned ih methods) (blocks_absent noBlocks)

end Ecma262.Runtime.ExpressionCoverage.Classes.Methods

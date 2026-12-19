module

public import Ecma262.Runtime.ExpressionCoverage.Functions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions
open Grammar SourceCode AnnexC StrictMode

variable {ctx : Context} {k : NT} {x n : Node} {src : Source} {addr : List Nat}

private def emptyList : List Node → Bool
  | [.production .FunctionStatementList _ _ []] => true
  | _ => false

/-- In all four grammar alternatives, the last five children are the
parameters, right parenthesis, left brace, body and right brace. This
test allows identifier lists including a trailing comma or rest name. -/
def plain (x : Node) : Bool :=
  x.symbol.any kinds.contains &&
    x.children.reverse[4]?.any (fun params =>
      !params.contains .BindingPattern && !params.contains .Initializer) &&
    emptyList (codeOf x)

private theorem emptyList_iff (xs : List Node) :
    emptyList xs = true ↔ ∃ ts ρ, xs = [.production .FunctionStatementList ts ρ []] := by
  constructor
  · intro yes
    unfold emptyList at yes
    split at yes
    · exact ⟨_,_,rfl⟩
    · contradiction
  · rintro ⟨_,_,rfl⟩
    rfl

theorem plain_fields (d : Form) :
    plain d.node = true ↔ d.parameters.contains .BindingPattern = false ∧
      d.parameters.contains .Initializer = false ∧
      ∃ ts ρ, d.code.children = [.production .FunctionStatementList ts ρ []] := by
  have pos : d.node.symbol.any kinds.contains = true ∧
      d.node.children.reverse[4]? = some d.parameters ∧ codeOf d.node = d.code.children := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩
  simp [plain,pos.1,pos.2.1,pos.2.2,emptyList_iff,and_assoc]

theorem plain_iff (p : Input ctx k x) (m : k ∈ kinds) : plain x = true ↔ Plain x := by
  constructor
  · intro yes
    obtain ⟨d,rfl,_⟩ := shape p m
    exact ⟨d,rfl,(plain_fields d).mp yes⟩
  · rintro ⟨d,rfl,h⟩
    exact (plain_fields d).mpr h

theorem typed_plain (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (yes : plain x = true) : Typed ctx x :=
  plain_script p m ok found query aligned ((plain_iff p m).mp yes)

end Ecma262.Runtime.ExpressionCoverage.Functions

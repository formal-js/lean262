module

public import Ecma262.Runtime.ExpressionCoverage.Patterns.Build

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar ExpressionCoverage
open Bindings (Retained Row)
open SourceAgreement.Localization.Layouts (rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- Binding grammar nodes dispatched through Destructuring.production. -/
def kinds : List NT :=
  [.BindingPattern,.ObjectBindingPattern,.ArrayBindingPattern,.BindingRestProperty,
   .BindingPropertyList,.BindingElementList,.BindingElisionElement,.BindingProperty,
   .BindingElement,.SingleNameBinding,.BindingRestElement]

def childKinds : List NT := kinds ++ [.BindingIdentifier,.PropertyName,.Elision,.Initializer]

/-- Each grammar symbol fixes an output shape. Track BoundNames even for
list fragments and intermediate elements, before the complete pattern
is assembled. A shorthand property always uses a simple name. -/
inductive Output : NT → Node → PatternPiece → Prop where
  | binding {b : IR.Pattern} (names : boundNames x = .ok b.names) :
      Output .BindingPattern x (.binding b)
  | object {b : IR.Pattern} (names : boundNames x = .ok b.names) :
      Output .ObjectBindingPattern x (.binding b)
  | array {b : IR.Pattern} (names : boundNames x = .ok b.names) :
      Output .ArrayBindingPattern x (.binding b)
  | restProperty {t : IR.Target} (names : boundNames x = .ok t.names) :
      Output .BindingRestProperty x (.rest t)
  | restElement {t : IR.Target} (names : boundNames x = .ok t.names) :
      Output .BindingRestElement x (.rest t)
  | properties {ps : List IR.PatProperty}
      (names : boundNames x = .ok (ps.flatMap fun p => p.element.target.names)) :
      Output .BindingPropertyList x (.properties ps)
  | property {ps : List IR.PatProperty}
      (names : boundNames x = .ok (ps.flatMap fun p => p.element.target.names)) :
      Output .BindingProperty x (.properties ps)
  | entries {es : List IR.PatEntry}
      (names : boundNames x = .ok (es.flatMap fun p => p.element.target.names)) :
      Output .BindingElementList x (.entries es)
  | entry {es : List IR.PatEntry}
      (names : boundNames x = .ok (es.flatMap fun p => p.element.target.names)) :
      Output .BindingElisionElement x (.entries es)
  | element {e : IR.PatElement} (names : boundNames x = .ok e.target.names) :
      Output .BindingElement x (.element e)
  | single (names : boundNames x = .ok [n]) :
      Output .SingleNameBinding x (.element (.mk (.bindingName n) init))
  | id (names : boundNames x = .ok [n]) :
      Output .BindingIdentifier x (.part (.name n false))
  | key {key : IR.PropName} : Output .PropertyName x (.part (.literal (.propertyName key)))
  | init : Output .Initializer x (.part (.expression e))
  | gap : Output .Elision x (.part (.literal (.elision i)))

/-- Synchronize an expanded generated grammar row with the child outputs. -/
inductive Values : List Atom → List Node → List PatternPiece → Prop where
  | nil : Values [] [] []
  | word (more : Values row xs parts) :
      Values (.word w :: row) (.terminal ts :: xs) (.part (.word w) :: parts)
  | call (head : Output k (.production k ts ρ ys) part) (more : Values row xs parts) :
      Values (.call k args :: row) (.production k ts ρ ys :: xs) (part::parts)

def Result (ctx : Context) (k : NT) (ts : Grammar.Stream) (ρ : Env)
    (xs : List Node) (parts : List PatternPiece) : Prop :=
  ∃ p, Destructuring.production ctx.cfg k parts = .ok p ∧
    Output k (.production k ts ρ xs) p

theorem joined (a : boundNames x = .ok ns) (b : boundNames y = .ok ms) :
    (do return (← boundNames x) ++ (← boundNames y) : ModuleResult (List JSString)) =
    .ok (ns ++ ms) := by rw [a,b]; rfl

end Ecma262.Runtime.StatementAudit.BindingPatterns

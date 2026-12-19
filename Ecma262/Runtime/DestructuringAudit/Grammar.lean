module

public import Ecma262.Runtime.DestructuringAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open Grammar
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

/-- A syntactic word or nonterminal at the level used by the compiler.
The parse itself enforces all arguments and conditions. -/
inductive Slot where
  | word (w : List Nat)
  | nt (name : NT)

def slot : Node → Slot
  | .terminal span => .word (spelling span)
  | .token nt .. | .production nt .. => .nt nt

/-- Check *both* alternatives at every optional atom. A new atom kind
or production shape without a corresponding obligation fails coverage. -/
def casesFor (P : List Slot → Prop) : Atom → Prop
  | .word w => P [.word w]
  | .call nt _ => P [.nt nt]
  | .opt a => P [] ∧ casesFor P a
  | _ => False

def variants (P : List Slot → Prop) : List Atom → Prop
  | [] => P []
  | a :: xs => casesFor (fun first => variants (fun rest => P (first ++ rest)) xs) a

theorem realized (d : Derivation c g ρ body ts rest) (P : List Slot → Prop)
    (casesCovered : variants P body) : P (d.forest.map slot) := by
  induction d generalizing P with
  | done => exact casesCovered
  | word spell _ ih =>
    simp only [variants,casesFor,List.singleton_append] at casesCovered
    simp only [Derivation.forest,List.map_cons,slot]
    have head := ih _ casesCovered
    simpa [spelling,spell] using head
  | call _ _ _ _ _ _ ih =>
    simp only [variants,casesFor,List.singleton_append] at casesCovered
    exact ih _ casesCovered
  | take _ ih =>
    simp only [variants,casesFor,List.nil_append] at casesCovered
    exact ih _ casesCovered.2
  | skip _ ih =>
    simp only [variants,casesFor,List.nil_append] at casesCovered
    exact ih _ casesCovered.1
  | chars | char | token | noLT | look => exact False.elim casesCovered

/-- Arbitrary results of child translations. There is no purity or
constant-value restriction on the programs they carry. -/
structure Children where
  name : JSString
  arg : Syntax.Expr
  defaultExpr : Syntax.Expr
  binding : IR.Pattern
  assignment : IR.Pattern
  rest : IR.Target
  prop : IR.PropName
  lhs : IR.Target
  elem : IR.PatElement
  defaultValue : Option IR.Code
  holes : Nat
  priorProperties : List IR.PatProperty
  nextProperties : List IR.PatProperty
  priorEntries : List IR.PatEntry
  nextEntries : List IR.PatEntry

def Children.simple (d : Children) : Syntax.Expr := {d.arg with target := .simple}

def Children.identifier (d : Children) : Syntax.Expr :=
  { d.arg with
    target := .simple, identifier := some d.name, isIdentifierRef := true
    oversizedIdentifier := none }

private def word (w : List Nat) : PatternPiece := .part (.word w)
private def expr (x : Syntax.Expr) : PatternPiece := .part (.expression x)
private def elision (n : Nat) : PatternPiece := .part (.literal (.elision n))

/-- Exact input and output of a pattern production for each concrete
right-hand side, accounting for every combination of elisions, optional
commas, rest clauses and initializers. -/
def obligations (cfg : Config) (d : Children) (nt : NT) (shape : List Slot) : Prop :=
  let use := fun parts result => Destructuring.production cfg nt parts = .ok result
  let obj := Destructuring.objectCode cfg.strict (nt == .ObjectBindingPattern)
  let arr := Destructuring.arrayCode cfg.strict (nt == .ArrayBindingPattern)
  let props := d.priorProperties
  let entries := d.priorEntries
  let t := d.rest
  let n := d.holes
  let initial := expr d.defaultExpr
  let named := PatternPiece.part (.name d.name false)
  let defaultRhs := some d.defaultExpr.code
  match shape with
  | [.nt .ObjectBindingPattern] | [.nt .ArrayBindingPattern] =>
    use [.binding d.binding] (.binding d.binding)
  | [.nt .ObjectAssignmentPattern] | [.nt .ArrayAssignmentPattern] =>
    use [.assignment d.assignment] (.assignment d.assignment)
  | [.word [123],.word [125]] => use [word [123],word [125]] (obj [] none)
  | [.word [123],.nt .BindingRestProperty,.word [125]]
  | [.word [123],.nt .AssignmentRestProperty,.word [125]] =>
    use [word [123],.rest t,word [125]] (obj [] (some t))
  | [.word [123],.nt .BindingPropertyList,.word [125]]
  | [.word [123],.nt .AssignmentPropertyList,.word [125]] =>
    use [word [123],.properties props,word [125]] (obj props none)
  | [.word [123],.nt .BindingPropertyList,.word [44],.word [125]]
  | [.word [123],.nt .AssignmentPropertyList,.word [44],.word [125]] =>
    use [word [123],.properties props,word [44],word [125]] (obj props none)
  | [.word [123],.nt .BindingPropertyList,.word [44],.nt .BindingRestProperty,.word [125]]
  | [.word [123],.nt .AssignmentPropertyList,.word [44],.nt .AssignmentRestProperty,.word [125]] =>
    use [word [123],.properties props,word [44],.rest t,word [125]] (obj props (some t))
  | [.word [91],.word [93]] => use [word [91],word [93]] (arr [] 0 none)
  | [.word [91],.nt .Elision,.word [93]] =>
    use [word [91],elision n,word [93]] (arr [] n none)
  | [.word [91],.nt .BindingRestElement,.word [93]]
  | [.word [91],.nt .AssignmentRestElement,.word [93]] =>
    use [word [91],.rest t,word [93]] (arr [] 0 (some t))
  | [.word [91],.nt .Elision,.nt .BindingRestElement,.word [93]]
  | [.word [91],.nt .Elision,.nt .AssignmentRestElement,.word [93]] =>
    use [word [91],elision n,.rest t,word [93]] (arr [] n (some t))
  | [.word [91],.nt .BindingElementList,.word [93]]
  | [.word [91],.nt .AssignmentElementList,.word [93]] =>
    use [word [91],.entries entries,word [93]] (arr entries 0 none)
  | [.word [91],.nt .BindingElementList,.word [44],.word [93]]
  | [.word [91],.nt .AssignmentElementList,.word [44],.word [93]] =>
    use [word [91],.entries entries,word [44],word [93]] (arr entries 0 none)
  | [.word [91],.nt .BindingElementList,.word [44],.nt .Elision,.word [93]]
  | [.word [91],.nt .AssignmentElementList,.word [44],.nt .Elision,.word [93]] =>
    use [word [91],.entries entries,word [44],elision n,word [93]] (arr entries n none)
  | [.word [91],.nt .BindingElementList,.word [44],.nt .BindingRestElement,.word [93]]
  | [.word [91],.nt .AssignmentElementList,.word [44],.nt .AssignmentRestElement,.word [93]] =>
    use [word [91],.entries entries,word [44],.rest t,word [93]] (arr entries 0 (some t))
  | [.word [91],.nt .BindingElementList,.word [44],.nt .Elision,.nt .BindingRestElement,.word [93]]
  | [.word [91],.nt .AssignmentElementList,.word [44],.nt .Elision,.nt .AssignmentRestElement,.word [93]] =>
    use [word [91],.entries entries,word [44],elision n,.rest t,word [93]] (arr entries n (some t))
  | [.word [46,46,46],.nt .BindingIdentifier] =>
    use [word [46,46,46],named] (.rest (.bindingName d.name))
  | [.word [46,46,46],.nt .BindingPattern] =>
    use [word [46,46,46],.binding d.binding] (.rest (.binding d.binding))
  | [.word [46,46,46],.nt .DestructuringAssignmentTarget] =>
    use [word [46,46,46],.target (Destructuring.expressionTarget d.simple)]
      (.rest (Destructuring.expressionTarget d.simple)) ∧
    (if nt == .AssignmentRestProperty then
      Destructuring.production cfg nt [word [46,46,46],.target (.assignment d.assignment)] =
        .error .syntaxError
     else use [word [46,46,46],.target (.assignment d.assignment)] (.rest (.assignment d.assignment)))
  | [.nt .AssignmentProperty] | [.nt .BindingProperty] =>
    use [.properties props] (.properties props)
  | [.nt .AssignmentPropertyList,.word [44],.nt .AssignmentProperty]
  | [.nt .BindingPropertyList,.word [44],.nt .BindingProperty] =>
    use [.properties props,word [44],.properties d.nextProperties]
      (.properties (props ++ d.nextProperties))
  | [.nt .AssignmentElisionElement] | [.nt .BindingElisionElement] =>
    use [.entries entries] (.entries entries)
  | [.nt .AssignmentElementList,.word [44],.nt .AssignmentElisionElement]
  | [.nt .BindingElementList,.word [44],.nt .BindingElisionElement] =>
    use [.entries entries,word [44],.entries d.nextEntries] (.entries (entries ++ d.nextEntries))
  | [.nt .BindingElement] | [.nt .AssignmentElement] =>
    use [.element d.elem] (.entries [.mk 0 d.elem])
  | [.nt .Elision,.nt .BindingElement] | [.nt .Elision,.nt .AssignmentElement] =>
    use [elision n,.element d.elem] (.entries [.mk n d.elem])
  | [.nt .SingleNameBinding] =>
    if nt == .BindingProperty then
      let e := IR.PatElement.mk (.bindingName d.name) d.defaultValue
      use [.element e] (Destructuring.shorthand d.name e)
    else use [.element d.elem] (.element d.elem)
  | [.nt .PropertyName,.word [58],.nt .BindingElement]
  | [.nt .PropertyName,.word [58],.nt .AssignmentElement] =>
    use [.part (.literal (.propertyName d.prop)),word [58],.element d.elem]
      (.properties [.mk d.prop d.elem])
  | [.nt .BindingIdentifier] => use [named] (.element (.mk (.bindingName d.name) none))
  | [.nt .BindingIdentifier,.nt .Initializer] =>
    use [named,initial] (.element (.mk (.bindingName d.name) defaultRhs))
  | [.nt .BindingPattern] => use [.binding d.binding] (.element (.mk (.binding d.binding) none))
  | [.nt .BindingPattern,.nt .Initializer] =>
    use [.binding d.binding,initial] (.element (.mk (.binding d.binding) defaultRhs))
  | [.nt .IdentifierReference] =>
    use [expr d.identifier]
      (Destructuring.shorthand d.name (.mk (Destructuring.expressionTarget d.identifier) none))
  | [.nt .IdentifierReference,.nt .Initializer] =>
    use [expr d.identifier,initial]
      (Destructuring.shorthand d.name (.mk (Destructuring.expressionTarget d.identifier) defaultRhs))
  | [.nt .DestructuringAssignmentTarget] =>
    use [.target d.lhs] (.element (.mk d.lhs none))
  | [.nt .DestructuringAssignmentTarget,.nt .Initializer] =>
    use [.target d.lhs,initial] (.element (.mk d.lhs defaultRhs))
  | [.nt .LeftHandSideExpression] =>
    use [expr d.simple] (.target (Destructuring.expressionTarget d.simple)) ∧
    use [.assignment d.assignment] (.target (.assignment d.assignment)) ∧
    Destructuring.production cfg nt [expr {d.arg with target := .webCompat}] = .error .syntaxError ∧
    Destructuring.production cfg nt [expr {d.arg with target := .invalid}] = .error .syntaxError
  | _ => False

theorem coverage (cfg : Config) (d : Children) (c : Config) :
    ∀ nt ∈ symbols, ∀ rule ∈ productions c nt,
      variants (obligations cfg d nt) rule.rhs := by
  repeat' first
    | exact rfl
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | exact (List.forall_mem_nil _)
    | apply And.intro

/-- A grammar-derived check for the exact emitted child sequence, not
just a check of representative strings. The permit/skip decisions for
the optional atoms are those in the derivation. -/
theorem parsed (cfg : Config) (d : Children) {c : Config}
    (mem : nt ∈ symbols) (selected : rule ∈ productions c nt)
    (tree : Derivation c (productions c) ρ rule.rhs ts rest) :
    obligations cfg d nt (tree.forest.map slot) :=
  realized tree _ (coverage cfg d c nt mem rule selected)

end Ecma262.Runtime.DestructuringAudit

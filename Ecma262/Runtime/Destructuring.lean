module

public import Ecma262.Runtime.Destructuring.Evaluation
public import Ecma262.Runtime.Syntax

@[expose] public section

namespace Ecma262.Runtime

/-- Intermediate results of the lowering of binding and assignment
patterns. -/
inductive PatternPiece : Type 1 where
  | part (p : Syntax.Part)
  | binding (p : IR.Pattern)
  | assignment (p : IR.Pattern)
  | element (e : IR.PatElement)
  | target (target : IR.Target)
  | rest (target : IR.Target)
  | properties (items : List IR.PatProperty)
  | entries (items : List IR.PatEntry)

namespace Destructuring
open Grammar Syntax

def handles : NT → Bool
  | .BindingPattern | .ObjectBindingPattern | .ArrayBindingPattern | .BindingRestProperty
  | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
  | .BindingElement | .SingleNameBinding | .BindingRestElement
  | .AssignmentPattern | .ObjectAssignmentPattern | .ArrayAssignmentPattern | .AssignmentRestProperty
  | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement | .AssignmentProperty
  | .AssignmentElement | .AssignmentRestElement | .DestructuringAssignmentTarget => true
  | _ => false

def compilePattern (binding : Bool) (p : IR.Pattern) : PatternPiece :=
  if binding then .binding p else .assignment p

def objectCode (strict binding : Bool) (items : List IR.PatProperty)
    (rest : Option IR.Target) : PatternPiece :=
  compilePattern binding (.object strict items rest)

def arrayCode (strict binding : Bool) (items : List IR.PatEntry)
    (trailing : Nat) (rest : Option IR.Target) : PatternPiece :=
  compilePattern binding (.array strict items trailing rest)

def objectProduction (strict : Bool) (nt : NT) (parts : List PatternPiece) :
    Translation PatternPiece := do
  let emit := objectCode strict (nt == .ObjectBindingPattern)
  match parts with
  | [.part (.word [123]),.part (.word [125])] => return emit [] none
  | [.part (.word [123]),.rest target,.part (.word [125])] => return emit [] (some target)
  | [.part (.word [123]),.properties ps,.part (.word [125])]
  | [.part (.word [123]),.properties ps,.part (.word [44]),.part (.word [125])] => return emit ps none
  | [.part (.word [123]),.properties ps,.part (.word [44]),.rest t,.part (.word [125])] =>
    return emit ps (some t)
  | _ => throw (.unsupported (some nt))

def arrayProduction (strict : Bool) (nt : NT) (parts : List PatternPiece) :
    Translation PatternPiece := do
  let emit := arrayCode strict (nt == .ArrayBindingPattern)
  let .part (.word [91]) :: tail := parts | throw (.unsupported (some nt))
  let (entries,suffix) := match tail with
    | .entries es :: .part (.word [44]) :: more => (es,more)
    | [.entries es,.part (.word [93])] => (es,[.part (.word [93])])
    | _ => ([],tail)
  match suffix with
  | [.part (.word [93])] => return emit entries 0 none
  | [.rest t,.part (.word [93])] => return emit entries 0 (some t)
  | [.part (.literal (.elision n)),.part (.word [93])] => return emit entries n none
  | [.part (.literal (.elision n)),.rest t,.part (.word [93])] => return emit entries n (some t)
  | _ => throw (.unsupported (some nt))

def shorthand (name : JSString) (e : IR.PatElement) : PatternPiece :=
  .properties [.mk (.text name) e]

/-- A simple target of a destructuring assignment. -/
def expressionTarget (x : Syntax.Expr) : IR.Target := .expression x.code x.assignedName

def assignmentShorthand (x : Syntax.Expr) (init : Option IR.Code) :
    Translation PatternPiece := do
  unless x.target == .simple do throw .syntaxError
  if x.isIdentifierRef && x.oversizedIdentifier.isSome then
    return .properties [.mk .unavailable (.mk (expressionTarget x) init)]
  let some name := x.assignedName | throw .syntaxError
  return shorthand name (.mk (expressionTarget x) init)

/-- An array or object literal in target position arrives as the
AssignmentPattern parse of that same span, through Grammar.Refines.
Ordinary expression targets must be simple even in web-compatible code. -/
def assignmentTarget : PatternPiece → Translation PatternPiece
  | .assignment p => .ok (.target (.assignment p))
  | .part (.expression x) =>
    if x.target == .simple then .ok (.target (expressionTarget x)) else .error .syntaxError
  | _ => .error (.unsupported (some .DestructuringAssignmentTarget))

def production (cfg : Config) (nt : NT) (parts : List PatternPiece) :
    Translation PatternPiece := do
  match nt,parts with
  | .ObjectBindingPattern,_ | .ObjectAssignmentPattern,_ => objectProduction cfg.strict nt parts
  | .ArrayBindingPattern,_ | .ArrayAssignmentPattern,_ => arrayProduction cfg.strict nt parts
  | .BindingPattern,[.binding p] => return .binding p
  | .AssignmentPattern,[.assignment p] => return .assignment p
  | .DestructuringAssignmentTarget,[piece] => assignmentTarget piece
  | .AssignmentRestProperty,[.part (.word [46,46,46]),.target (.assignment _)] => throw .syntaxError
  | .AssignmentRestProperty,[.part (.word [46,46,46]),.target t]
  | .AssignmentRestElement,[.part (.word [46,46,46]),.target t] => return .rest t
  | .BindingRestElement,[.part (.word [46,46,46]),.binding p] => return .rest (.binding p)
  | .BindingRestProperty,[.part (.word [46,46,46]),.part (.name n false)]
  | .BindingRestElement,[.part (.word [46,46,46]),.part (.name n false)] =>
    return .rest (.bindingName n)
  | .SingleNameBinding,[.part (.name n false)] => return .element (.mk (.bindingName n) none)
  | .SingleNameBinding,[.part (.name n false),.part (.expression x)] =>
    return .element (.mk (.bindingName n) (some x.code))
  | .BindingElement,[.element e] => return .element e
  | .BindingElement,[.binding p] => return .element (.mk (.binding p) none)
  | .BindingElement,[.binding p,.part (.expression x)] =>
    return .element (.mk (.binding p) (some x.code))
  | .AssignmentElement,[.target t] => return .element (.mk t none)
  | .AssignmentElement,[.target t,.part (.expression x)] => return .element (.mk t (some x.code))
  | .BindingProperty,[.element (.mk (.bindingName n) init)] =>
    return shorthand n (.mk (.bindingName n) init)
  | .AssignmentProperty,[.part (.expression x)] => assignmentShorthand x none
  | .AssignmentProperty,[.part (.expression x),.part (.expression init)] =>
    assignmentShorthand x (some init.code)
  | .BindingProperty,[.part (.literal (.propertyName name)),.part (.word [58]),.element e]
  | .AssignmentProperty,[.part (.literal (.propertyName name)),.part (.word [58]),.element e] =>
    return .properties [.mk name e]
  | .BindingPropertyList,[.properties ps] | .AssignmentPropertyList,[.properties ps] =>
    return .properties ps
  | .BindingPropertyList,[.properties ps,.part (.word [44]),.properties qs]
  | .AssignmentPropertyList,[.properties ps,.part (.word [44]),.properties qs] =>
    return .properties (ps ++ qs)
  | .BindingElisionElement,[.element e] | .AssignmentElisionElement,[.element e] =>
    return .entries [.mk 0 e]
  | .BindingElisionElement,[.part (.literal (.elision n)),.element e]
  | .AssignmentElisionElement,[.part (.literal (.elision n)),.element e] =>
    return .entries [.mk n e]
  | .BindingElementList,[.entries es] | .AssignmentElementList,[.entries es] =>
    return .entries es
  | .BindingElementList,[.entries es,.part (.word [44]),.entries fs]
  | .AssignmentElementList,[.entries es,.part (.word [44]),.entries fs] =>
    return .entries (es ++ fs)
  | _,_ => throw (.unsupported (some nt))

end Destructuring
end Ecma262.Runtime

module

public import Ecma262.Runtime.RegExp
public import Ecma262.Runtime.Template

@[expose] public section

namespace Ecma262.Runtime.LiteralBounds
open Grammar

/-- Evaluation performs both CodePointsToString operations before
RegExpCreate. An absent String has no command result. It does not
induce a SyntaxError or a RangeError. -/
def regExpEvaluation (r : Realm) (literal : Node) : Program Value := do
  let some (pattern,flags) := literal.regExpLiteral | required none
  return .object (← regExpCreate r (.string pattern) (.string flags))

/-- Only tagged templates have a raw projection. For untagged ones the
value needed at each step of evaluation is just the component's TV. -/
def cooked (t : Node) : Option JSString :=
  if t.contains .NotEscapeSequence then none else tv t

/-- Keep the remaining substitutions and their evaluations separate.
The middle-list accumulator excludes the head and first substitution.
A missing TV blocks the current step, preserving all earlier effects. -/
def spans (r : Realm) (previous : Option JSString) :
    List Node → List Evaluation → Program JSString
  | [tail],[] => do
    let some last := cooked tail | required none
    match previous with
    | none => return last
    | some middle => buildString (middle.val ++ last.val)
  | part :: parts, expr :: rest => do
    let some text := cooked part | required none
    let value ← templateSubString r expr
    let front := (previous.getD JSString.empty).val
    let joined ← buildString (front ++ text.val ++ value.val)
    spans r (some joined) parts rest
  | _,_ => required none

def untagged (r : Realm) : List Node → List Evaluation → Evaluation
  | [part],[] => do
    let some text := cooked part | required none
    return .value (.string text)
  | head :: parts, expr :: rest => do
    let some first := cooked head | required none
    let sub ← templateSubString r expr
    let tail ← spans r none parts rest
    return .value (.string (← buildString (first.val ++ sub.val ++ tail.val)))
  | _,_ => required none

def templateEvaluation (r : Realm) (literal : Node) (subs : List Evaluation) : Evaluation :=
  untagged r (templateTokens literal) subs

/-- GetTemplateObject needs raw and cooked components only on a cache
miss, after tag evaluation and before evaluating any substitution. -/
def getTemplateObject (r : Realm) (site : TemplateSite) (literal : Node) : Program ObjectId := do
  if let some obj ← Program.issue (.templateObject r site) then return obj
  let some parts := templateParts literal | required none
  let template ← arrayCreate r parts.length
  let rawObj ← arrayCreate r parts.length
  initializeTemplate template rawObj parts
  Program.issue (.cacheTemplate r site template)
  return template

def arguments (r : Realm) (site : TemplateSite) (literal : Node)
    (subs : List Evaluation) : Arguments := do
  let template ← getTemplateObject r site literal
  return .object template :: (← substitutionEvaluation r subs)

def taggedTemplate (r : Realm) (tag : Evaluation) (site : TemplateSite) (literal : Node)
    (subs : List Evaluation) (tailPosition : Bool) : Evaluation := do
  let (fn,ref) ← readOperand r (← tag)
  return .value (← evaluateCall fn ref (arguments r site literal subs) tailPosition)

end Ecma262.Runtime.LiteralBounds

module

public import Ecma262.Grammar.Template
public import Ecma262.Runtime.Expression

@[expose] public section

namespace Ecma262.Runtime
open Grammar (TemplatePart)

def templateDescriptor (value : Value) (enumerable : Bool) : Descriptor :=
  ⟨.data (some value) (some false),some enumerable,some false⟩

def defineTemplateEntry (template rawObj : ObjectId) (index : Nat)
    (part : TemplatePart) : Program Unit := do
  let k ← indexKey index
  let cooked := (part.cooked.map Value.string).getD .undefined
  definePropertyOrThrow template k (templateDescriptor cooked true)
  definePropertyOrThrow rawObj k (templateDescriptor (.string part.raw) true)

def initializeTemplate (template rawObj : ObjectId) (parts : List TemplatePart) :
    Program Unit := do
  for (part,i) in parts.zipIdx do defineTemplateEntry template rawObj i part
  let _ ← setIntegrityLevel rawObj .frozen
  definePropertyOrThrow template (key "raw") (templateDescriptor (.object rawObj) false)
  let _ ← setIntegrityLevel template .frozen
  return ()

/-- The cache key is a parse site in a realm. Equal source spellings
at distinct sites do not share the two arrays. Publish only after both
arrays and the non-enumerable raw property are frozen. -/
def getTemplateObject (r : Realm) (site : TemplateSite) (parts : List TemplatePart) :
    Program ObjectId := do
  if let some obj ← Program.issue (.templateObject r site) then return obj
  let template ← arrayCreate r parts.length
  let rawObj ← arrayCreate r parts.length
  initializeTemplate template rawObj parts
  Program.issue (.cacheTemplate r site template)
  return template

/-- Evaluate the embedded expressions without coercing their values. -/
def substitutionEvaluation (r : Realm) : List Evaluation → Arguments
  | [] => return []
  | expr :: rest => do
    let value ← evalValue r expr
    return value :: (← substitutionEvaluation r rest)

def templateArguments (r : Realm) (site : TemplateSite) (parts : List TemplatePart)
    (subs : List Evaluation) : Arguments := do
  let template ← getTemplateObject r site parts
  return .object template :: (← substitutionEvaluation r subs)

/-- MemberExpression and CallExpression use the same tag evaluation.
Keep the reference for EvaluateCall, including method receivers. -/
def taggedTemplate (r : Realm) (tag : Evaluation) (site : TemplateSite)
    (parts : List TemplatePart) (subs : List Evaluation) (tailPosition : Bool) : Evaluation := do
  let (fn,ref) ← readOperand r (← tag)
  return .value (← evaluateCall fn ref (templateArguments r site parts subs) tailPosition)

def templateSubString (r : Realm) (expr : Evaluation) : Program JSString := do
  interpret (toJSString r.options (← evalValue r expr))

/-- Left-to-right evaluation of TemplateMiddleList. The accumulated
string contains exactly the already evaluated prefix of the middle list,
which excludes the initial TemplateHead and its first expression. -/
def templateSpans (r : Realm) (previous : Option JSString) :
    List TemplatePart → List Evaluation → Program JSString
  | [tail],[] => do
    let some last := tail.cooked | required none
    match previous with
    | none => return last
    | some middle => buildString (middle.val ++ last.val)
  | part :: parts, expr :: rest => do
    let some text := part.cooked | required none
    let value ← templateSubString r expr
    let front := (previous.getD JSString.empty).val
    let joined ← buildString (front ++ text.val ++ value.val)
    templateSpans r (some joined) parts rest
  | _,_ => required none

def templateEvaluation (r : Realm) : List TemplatePart → List Evaluation → Evaluation
  | [part],[] => do
    let some text := part.cooked | required none
    return .value (.string text)
  | head :: parts, expr :: rest => do
    let some first := head.cooked | required none
    let sub ← templateSubString r expr
    let spans ← templateSpans r none parts rest
    return .value (.string (← buildString (first.val ++ sub.val ++ spans.val)))
  | _,_ => required none

end Ecma262.Runtime

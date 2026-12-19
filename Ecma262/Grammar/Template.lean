module

public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Grammar

/-- A missing cooked value represents ECMAScript undefined. In particular,
it is distinct from a cooked empty string and has a defined raw spelling. -/
structure TemplatePart where
  cooked : Option JSString
  raw : JSString
  deriving DecidableEq

namespace Template

/-- Only source line breaks are normalized. For example, the source
characters reverse solidus and r are copied verbatim into the raw value. -/
def normalizeLines (afterCR : Bool) : List CodePoint → Units
  | [] => []
  | p :: ps =>
    if p.val = 13 then 10 :: normalizeLines true ps
    else if afterCR && p.val == 10 then normalizeLines false ps
    else UTF16.encode p ++ normalizeLines false ps

def rawUnits := normalizeLines false

def rawText (node : Node) : Units := rawUnits (node.span.flatMap Token.text)

def lexicalNode : Node → Node
  | .token _ _ [n] => n
  | n => n

/-- TRV on either scanner goal follows its sole grammar child. The
goal's span includes delimiters which do not belong to the raw value. -/
def component : Node → Node
  | .production .Template _ _ [n] | .production .TemplateSubstitutionTail _ _ [n] => n
  | n => n

/-- The grammar makes the opening delimiter one child and the closing
delimiter one child, including when the latter is the two characters ${. -/
def rawComponent (node : Node) : Option Units := do
  let n := component (lexicalNode node)
  match n.symbol with
  | some .NoSubstitutionTemplate | some .TemplateHead
  | some .TemplateMiddle | some .TemplateTail =>
    match n.children with
    | [_,_] => return []
    | [_,chars,_] => return rawText chars
    | _ => none
  | _ => return rawText n

/-- The complete TemplateCharacter is consumed at once. In particular
an octal spelling in a template is NotEscapeSequence even in Annex B. -/
def cookedCharacter (node : Node) : Option Units := do
  match node.children with
  | [_,.production .NotEscapeSequence ..] => none
  | [_,escape@(.production .TemplateEscapeSequence ..)] => escapeSV escape
  | [.production .LineContinuation ..] => return []
  | [.production .LineTerminatorSequence ..] => return rawText node
  | [_] =>
    let [n] := node.text | none
    return UTF16.encode (← asPoint n)
  | _ => none

def cookedUnits (node : Node) : Option Units :=
  node.fold fun n below => do
    match n with
    | .production .TemplateCharacter .. => cookedCharacter n
    | .production .TemplateEscapeSequence .. => escapeSV n
    | .production .LineContinuation .. => return []
    | .production .LineTerminatorSequence .. => return rawText n
    | .production .NotEscapeSequence .. => none
    | _ => return (← below.mapM id).flatten

end Template

def tv (node : Node) : Option JSString := Template.cookedUnits node >>= fromUnits

def trv (node : Node) : Option JSString := Template.rawComponent node >>= fromUnits

/-- The inner option is ECMAScript undefined. The outer option records
whether the operation can produce a value in the specified domain.
An oversized String has no value, even for a tagged template. -/
def templateString (node : Node) (raw : Bool) : Option (Option JSString) :=
  if raw then some <$> trv node
  else if node.contains .NotEscapeSequence then some none
  else some <$> tv node

/-- Keep exactly the lexical components and the immediately embedded
expressions, in order. No token inside a substitution expression belongs
to the surrounding template, even if the substitution is itself a template. -/
def templateChildren (node : Node) : List Node :=
  node.fold fun n below =>
    match n with
    | .production .TemplateLiteral .. | .production .SubstitutionTemplate ..
    | .production .TemplateSpans .. | .production .TemplateMiddleList .. => below.flatten
    | .production .Expression .. | .token .TemplateHead .. | .token .TemplateMiddle ..
    | .token .TemplateTail .. | .token .NoSubstitutionTemplate .. => [n]
    | _ => []

def templateExpressions (node : Node) : List Node :=
  (templateChildren node).filter (·.symbol == some .Expression)

def templateTokens (node : Node) : List Node :=
  (templateChildren node).filter (·.symbol != some .Expression)

def templateStrings (node : Node) (raw : Bool) : Option (List (Option JSString)) :=
  (templateTokens node).mapM (templateString · raw)

/-- A failed string length check is distinct from NotEscapeSequence.
Construct both projections for the runtime representation. -/
def templatePart (token : Node) : Option TemplatePart := do
  let raw ← trv token
  return ⟨← templateString token false,raw⟩

def templateParts (node : Node) : Option (List TemplatePart) :=
  (templateTokens node).mapM templatePart

/-- The early errors inspect the number of components and the presence
of NotEscapeSequence. Failure to represent a TV or TRV in the String
type does not itself make a component the ECMAScript value undefined. -/
def validTemplate (node : Node) : Bool := Id.run do
  let .production .TemplateLiteral _ params _ := node | return false
  let tokens := templateTokens node
  return decide (tokens.length < 2^32) &&
    (params .Tagged || tokens.all (fun t => !t.contains .NotEscapeSequence))

theorem templateStrings_length (node : Node) (raw : Bool) {strings : List (Option JSString)}
    (result : templateStrings node raw = some strings) :
    strings.length = (templateTokens node).length := by
  unfold templateStrings at result
  generalize templateTokens node = ts at *
  induction ts generalizing strings with
  | nil => simp at result; subst strings; rfl
  | cons t ts ih =>
    cases head : templateString t raw <;> cases tail : ts.mapM (templateString · raw) <;>
      simp [List.mapM_cons,head,tail] at result
    subst strings
    exact congrArg Nat.succ (ih tail)

end Ecma262.Grammar

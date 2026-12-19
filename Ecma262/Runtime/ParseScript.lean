module

public import Ecma262.Runtime.Modules

@[expose] public section

namespace Ecma262

/-- The conversion has a String result only within the language's length
bound. Concatenating the encodings preserves even isolated surrogates. -/
def UTF16.codePointsToString (points : List CodePoint) : Option JSString :=
  if fits : (points.flatMap UTF16.encode).length < 2^53 then
    some ⟨points.flatMap UTF16.encode,fits⟩
  else none

theorem UTF16.codePoints_roundtrip (s : JSString) :
    codePointsToString (stringToCodePoints s) = some s := by
  have same : (stringToCodePoints s).flatMap encode = s.val := by
    simpa [stringToCodePoints,List.flatMap_map,Function.comp_def] using scan_roundtrip s.val
  unfold codePointsToString
  split
  · exact congrArg some (Subtype.ext same)
  · exact False.elim (by rename_i bad; rw [same] at bad; exact bad s.property)

namespace Runtime
open Grammar

inductive SourceText where
  | string (text : JSString)
  | points (text : Source)

def SourceText.pointsOf : SourceText → Source
  | .string s => UTF16.stringToCodePoints s
  | .points xs => xs

/-- The error list is nonempty by construction. This implementation
reports the first error it encounters, as permitted by ParseText. -/
structure SyntaxErrors where
  first : ObjectId
  more : List ObjectId := []

abbrev ParseResult (α : Type) := Except SyntaxErrors α

def reportSyntaxErrors (r : Realm) (p : Program α) : Program (ParseResult α) := do
  match ← p.capture with
  | .ok x => return .ok x
  | .error (.fault .syntaxError) =>
    let err ← alloc (errorCell (r.errorProto (.native .syntaxError)))
    return .error {first := err}
  | .error e => .fail e

def parseScriptCode (r : Realm) (text : SourceText) (opts : ScriptSyntax.Options) : Program Node := do
  let cfg : Config := {annexB := r.browser}
  let some node ← Program.issue (.parse cfg .Script [] text.pointsOf) | .raise .syntaxError
  unless runtimeCoversReady node do return ← .issue (.outsideFragment node.symbol)
  sourceLiterals r.browser node (SourceCode.check .script (sourceFeatures r opts) node)
  checkSource r opts .script node
  match ScriptSyntax.translatedScript r opts cfg node with
  | .error e => syntaxFailure e
  | .ok _ => return node

def parseScript (r : Realm) (text : SourceText) (hostDefined : Option Nat := none)
    (opts : ScriptSyntax.Options := {}) : Program (ParseResult Nat) :=
  reportSyntaxErrors r do
    let code ← parseScriptCode r text opts
    Program.issue (.newScript {realm := r,code,hostDefined})

def parseSourceModule (r : Realm) (text : SourceText) (hostDefined : Option Nat := none)
    (opts : ScriptSyntax.Options := {}) : Program (ParseResult ModuleId) :=
  reportSyntaxErrors r (parseModule r text.pointsOf hostDefined opts)

def evaluateScriptRecord (id : Nat) (opts : ScriptSyntax.Options := {}) : Statement := do
  let record ← Program.issue (.readScript id)
  let r := record.realm
  match ScriptSyntax.translatedScript r opts {annexB := r.browser} record.code with
  | .error gap => syntaxFailure gap
  | .ok body => scriptEvaluation r id (body.denote r)

end Runtime
end Ecma262

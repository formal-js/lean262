module

public import Ecma262.Runtime.RegExpSymbols

@[expose] public section

namespace Ecma262.Runtime

def patternSlots := ["OriginalSource","OriginalFlags","RegExpRecord","RegExpMatcher"]

def regExpAlloc (r : Realm) (newTarget : ObjectId) : Program ObjectId := do
  let o ← ordinaryCreateFromConstructor r newTarget Realm.regExpProto patternSlots
  definePropertyOrThrow o (key "lastIndex") ⟨.data none (some true),some false,some false⟩
  return o

def patternString (r : Realm) : Value → Program JSString
  | .undefined => return JSString.empty
  | v => interpret (toJSString r.options v)

def regExpInitialize (r : Realm) (o : ObjectId) (pattern flags : Value) : Program ObjectId := do
  let source ← patternString r pattern
  let modifiers ← patternString r flags
  unless RegExp.validFlags modifiers do return ← .raise .syntaxError
  let some parsed ← Program.issue (.parsePattern r.browser source modifiers) | .raise .syntaxError
  let slots : RegExp.Slots := ⟨source,modifiers,parsed,r.browser⟩
  write o {(← read o).initializeSlots patternSlots with regExp := some slots}
  setLastIndex o 0
  return o

def regExpCreate (r : Realm) (pattern flags : Value) : Program ObjectId := do
  regExpInitialize r (← regExpAlloc r r.regExpConstructor) pattern flags

def regExpArguments (pattern flags : Value) (isPattern legacy : Bool) : Program (Value × Value) := do
  if let .object obj := pattern then
    let cell ← read obj
    if cell.regExpMatcher then
      if legacy && flags != .undefined then return ← .raise .typeError
      -- The four slots have value undefined between allocation and initialization.
      let source := (cell.regExp.map (fun slots => Value.string slots.source)).getD .undefined
      let original := (cell.regExp.map (fun slots => Value.string slots.flags)).getD .undefined
      return (source,if flags == .undefined then original else flags)
    if isPattern then
      let source ← get obj (key "source")
      let actual ← if flags == .undefined then get obj (key "flags") else pure flags
      return (source,actual)
  return (pattern,flags)

def regExpConstructor (r : Realm) (active : ObjectId) (target : Option ObjectId)
    (pattern flags : Value) : Program ObjectId := do
  let isPattern ← isRegExp r pattern
  if target.isNone && isPattern && flags == .undefined then
    let obj ← requireObject pattern
    if (← get obj (key "constructor")) == .object active then return obj
  let (source,actual) ← regExpArguments pattern flags isPattern false
  let obj ← regExpAlloc r (target.getD active)
  regExpInitialize r obj source actual

def regExpCompile (r : Realm) (recv pattern flags : Value) : Program Value := do
  let obj ← requireRegExp recv
  let (source,actual) ← regExpArguments pattern flags false true
  return .object (← regExpInitialize r obj source actual)

def regExpHasFlag (r : Realm) (recv : Value) (unit : Unit16) : Program Value := do
  let obj ← requireObject recv
  let cell ← read obj
  if cell.regExp.isSome || cell.undefinedSlots.contains "OriginalFlags" then
    let slots ← required cell.regExp
    return .boolean (slots.flags.val.contains unit)
  if obj == r.regExpProto then return .undefined
  .raise .typeError

def flagGetters : List (JSString × Unit16) :=
  [(lit "hasIndices",100),(lit "global",103),(lit "ignoreCase",105),(lit "multiline",109),
   (lit "dotAll",115),(lit "unicode",117),(lit "unicodeSets",118),(lit "sticky",121)]

def regExpFlags (r : Realm) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let mut units := []
  for (name,unit) in flagGetters do
    if (← get obj (.str name)).toBoolean r.options.web then units := unit :: units
  return .string (← buildString units.reverse)

def regExpSource (r : Realm) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let cell ← read obj
  if cell.regExp.isSome || cell.undefinedSlots.contains "OriginalSource" then
    let slots ← required cell.regExp
    return .string (← Program.issue (.escapePattern slots))
  if obj == r.regExpProto then return .string (lit "(?:)")
  .raise .typeError

def regExpToString (r : Realm) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let source ← interpret (toJSString r.options (← get obj (key "source")))
  let flags ← interpret (toJSString r.options (← get obj (key "flags")))
  return .string (← buildString ([47] ++ source.val ++ [47] ++ flags.val))

def regExpEscape (arg : Value) : Program Value := do
  let .string s := arg | .raise .typeError
  return .string (← buildString (RegExp.escape s))

def regExpMethod (r : Realm) (op : RegExpMethod) (recv a b : Value) : Program Value :=
  match op with
  | .escape => regExpEscape a
  | .exec => regExpExecMethod r recv a
  | .test => regExpTest r recv a
  | .toString => regExpToString r recv
  | .source => regExpSource r recv
  | .flags => regExpFlags r recv
  | .hasFlag u => regExpHasFlag r recv u
  | .matchOne => regExpMatch r recv a
  | .matchAll => regExpMatchAll r recv a
  | .search => regExpSearch r recv a
  | .replace => regExpReplace r recv a b
  | .split => regExpSplit r recv a b
  | .iteratorNext => regExpIteratorNext r recv
  | .compile => regExpCompile r recv a b

def stringPattern (r : Realm) (op : StringPatternMethod) (recv arg : Value) : Program Value := do
  Program.fromResult recv.requireObjectCoercible
  let symbol := match op with
    | .matchOne => r.matchSymbol
    | .matchAll => r.matchAllSymbol
    | .search => r.searchSymbol
  if let .object obj := arg then
    if op == .matchAll then StringFn.requireGlobal r obj
    if let some fn ← getMethod r arg (.sym symbol) then
      return ← call (.object fn) arg [recv]
  let s ← interpret (toJSString r.options recv)
  let flags := if op == .matchAll then Value.string (lit "g") else .undefined
  let rx ← regExpCreate r arg flags
  invokeValue r (.object rx) (.sym symbol) [.string s]

/-- Static early errors are independent of the order of inspection.
Check every defined input before a potential CodePointsToString domain
failure. The other literals stay in the list and cannot silently pass. -/
def literalOrder (xs : List Grammar.Node) :=
  xs.filter RegExp.readable ++ xs.filter (fun x => !RegExp.readable x)

theorem mem_literalOrder {x : Grammar.Node} {xs : List Grammar.Node} :
    x ∈ literalOrder xs ↔ x ∈ xs := by
  cases eq : RegExp.readable x <;> simp [literalOrder,eq]

def validateLiterals (annexB : Bool) (node : Grammar.Node) : Program Unit := do
  for literal in literalOrder (node.fold (α := List Grammar.Node) (fun n children => match n with
      | .token .RegularExpressionLiteral .. => [n]
      | _ => children.flatten)) do
    unless ← Program.issue (.literalValid annexB literal) do return ← .raise .syntaxError

end Ecma262.Runtime

module

public import Ecma262.Runtime.RegExpResults
public import Ecma262.Runtime.StringMethods

@[expose] public section

namespace Ecma262.Runtime

def requireRegExp (v : Value) : Program ObjectId := do
  let o ← requireObject v
  unless (← read o).regExpMatcher do return ← .raise .typeError
  return o

def setLastIndex (o : ObjectId) (index : Nat) : Program Unit :=
  set o (key "lastIndex") (.number (Number.ofInt index)) true

/-- Get and coerce lastIndex before reading the compiled pattern. Coercion
can invoke user code that changes the original flags and the matcher. -/
def regExpBuiltinExec (r : Realm) (rx : ObjectId) (s : JSString) : Program (Option ObjectId) := do
  let index ← get rx (key "lastIndex")
  let initial := (← interpret (toLength r.options index)).intForBits.toNat
  let slots ← required (← read rx).regExp
  let global := slots.flags.val.contains 103
  let sticky := slots.flags.val.contains 121
  let hasIndices := slots.flags.val.contains 100
  let full := RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags)
  let first := if global || sticky then initial else 0
  Program.repeatFrom first fun lastIndex => do
    if lastIndex > s.val.length then
      if global || sticky then setLastIndex rx 0
      return .inr none
    match ← Program.issue (.matchPattern slots s lastIndex) with
    | none =>
      if sticky then
        setLastIndex rx 0
        return .inr none
      return .inl (RegExp.advanceStringIndex s lastIndex full)
    | some result =>
      -- In full Unicode mode lastIndex becomes GetStringIndex(string, inputIndex).
      let lastIndex := RegExp.matchStart s full lastIndex
      if global || sticky then setLastIndex rx result.stop
      let array ← regExpResultArray r s lastIndex result slots.pattern hasIndices
      return .inr (some array)

def regExpExec (r : Realm) (obj : ObjectId) (s : JSString) : Program (Option ObjectId) := do
  let exec ← get obj (key "exec")
  if ← isCallable exec then
    match ← call exec (.object obj) [.string s] with
    | .null => return none
    | .object result => return some result
    | _ => .raise .typeError
  else
    let _ ← requireRegExp (.object obj)
    regExpBuiltinExec r obj s

def regExpExecMethod (r : Realm) (recv arg : Value) : Program Value := do
  let o ← requireRegExp recv
  let s ← interpret (toJSString r.options arg)
  return ((← regExpBuiltinExec r o s).map Value.object).getD .null

def regExpTest (r : Realm) (recv arg : Value) : Program Value := do
  let o ← requireObject recv
  let s ← interpret (toJSString r.options arg)
  return .boolean (← regExpExec r o s).isSome

end Ecma262.Runtime

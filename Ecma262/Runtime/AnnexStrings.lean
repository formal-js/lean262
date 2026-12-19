module

public import Ecma262.Runtime.AnnexStringIds
public import Ecma262.Runtime.StringMethods
public import Ecma262.Runtime.URI

@[expose] public section

namespace Ecma262.Runtime
namespace LegacyString

def unescaped (u : Unit16) : Bool :=
  decide (48 ≤ u.val ∧ u.val ≤ 57 ∨ 65 ≤ u.val ∧ u.val ≤ 90 ∨ 97 ≤ u.val ∧ u.val ≤ 122) ||
  (literalUnits "_@*+-./").contains u

/-- Two fixed-width uppercase hexadecimal digits, including any leading zero. -/
def digits (n : URI.Octet) : Units :=
  [URI.hexDigit ⟨n.val / 16,by omega⟩, URI.hexDigit ⟨n.val % 16,by omega⟩]

def escapeUnit (u : Unit16) : Units :=
  if unescaped u then [u]
  else if h : u.val < 256 then 37 :: digits ⟨u.val,h⟩
  else 37 :: 117 :: (digits ⟨u.val / 256,by omega⟩ ++ digits ⟨u.val % 256,by omega⟩)

/-- Specialization of ParseText to HexDigits[~Sep] and its MV. After the percent
sign only a lowercase u followed by four available units selects the long form.
An empty candidate and any unit outside HexDigit both cause parse failure. -/
def parseEscape : Units → Option (Unit16 × Nat)
  | a :: b :: rest =>
    if a = 117 then
      match rest with
      | c :: d :: e :: _ => do
        let hi ← URI.hexPair b c
        let lo ← URI.hexPair d e
        return (⟨256 * hi.val + lo.val,by omega⟩,5)
      | _ => none -- the two-unit candidate starts with 'u'
    else do
      let n ← URI.hexPair a b
      return (⟨n.val,by omega⟩,2)
  | _ => none

/-- A failed parse creates a SyntaxError as in ParseText. The error list is
discarded and scanning resumes immediately after the original percent sign. -/
def unescapeUnits (r : Realm) : Units → Program Units
  | [] => return []
  | u :: rest => do
    if u = 37 then
      match parseEscape rest with
      | some (v,advance) => return v :: (← unescapeUnits r (rest.drop advance))
      | none =>
        let _ ← alloc (errorCell (r.errorProto (.native .syntaxError)))
        return u :: (← unescapeUnits r rest)
    else return u :: (← unescapeUnits r rest)
termination_by us => us.length
decreasing_by all_goals simp <;> omega

def substr (r : Realm) (recv start len : Value) : Program Value := do
  let s ← StringFn.coerce r recv
  let size := s.val.length
  let i ← interpret (toClampedIndex r.options start size)
  let n ← if len = .undefined then pure size else StringFn.clamp r len size
  return .string (StringFn.interval s i (min (i+n) size))

def quoteAttribute (us : Units) : Units :=
  us.flatMap fun u => if u = 34 then literalUnits "&quot;" else [u]

end LegacyString

def legacyEscape (r : Realm) (v : Value) : Program Value := do
  let s ← interpret (toJSString r.options v)
  return .string (← buildString (s.val.flatMap LegacyString.escapeUnit))

def legacyUnescape (r : Realm) (v : Value) : Program Value := do
  let s ← interpret (toJSString r.options v)
  let result ← LegacyString.unescapeUnits r s.val
  return .string (← buildString result)

def createHTML (r : Realm) (contents : Value) (tag attr : JSString) (attrValue : Value) :
    Program JSString := do
  let s ← StringFn.coerce r contents
  let mut part1 ← buildString (60 :: tag.val)
  if attr ≠ JSString.empty then
    let v ← interpret (toJSString r.options attrValue)
    let escaped ← buildString (LegacyString.quoteAttribute v.val)
    part1 ← buildString (part1.val ++ [32] ++ attr.val ++ [61,34] ++ escaped.val ++ [34])
  let part2 ← buildString (part1.val ++ [62])
  let part3 ← buildString (part2.val ++ s.val)
  buildString (part3.val ++ [60,47] ++ tag.val ++ [62])

def legacyStringMethod (r : Realm) (op : LegacyStringMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let a := argument args 0
  let html := fun tag attr v => do return Value.string (← createHTML r recv tag attr v)
  let plain := fun tag => html tag JSString.empty (.string JSString.empty)
  match op with
  | .substr => LegacyString.substr r recv a (argument args 1)
  | .anchor => html (lit "a") (lit "name") a
  | .big => plain (lit "big")
  | .blink => plain (lit "blink")
  | .bold => plain (lit "b")
  | .fixed => plain (lit "tt")
  | .fontcolor => html (lit "font") (lit "color") a
  | .fontsize => html (lit "font") (lit "size") a
  | .italics => plain (lit "i")
  | .link => html (lit "a") (lit "href") a
  | .small => plain (lit "small")
  | .strike => plain (lit "strike")
  | .sub => plain (lit "sub")
  | .sup => plain (lit "sup")

end Ecma262.Runtime

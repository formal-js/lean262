module

public import Ecma262.Grammar.Normalization
public import Ecma262.Runtime.StringMethods

@[expose] public section

namespace Ecma262.Runtime

inductive OptionMismatch where
  | coerce | reject
  deriving DecidableEq

inductive StringDefault where
  | required | undefined | string (s : JSString)

def validateStringOption (r : Realm) (value : Value) (mismatch : OptionMismatch)
    (allowed : Option (List JSString)) (fallback : StringDefault) : Program (Option JSString) := do
  if value = .undefined then
    match fallback with
    | .required => return ← .raise .typeError
    | .undefined => return none
    | .string s => return some s
  if mismatch == .reject && value.kind != .string then return ← .raise .typeError
  let s ← interpret (toJSString r.options value)
  if let some options := allowed then
    unless options.contains s do
      return ← .raise (if mismatch == .reject then .typeError else .rangeError)
  return some s

def getStringOption (r : Realm) (options : ObjectId) (property : Key) (mismatch : OptionMismatch)
    (allowed : Option (List JSString)) (fallback : StringDefault) : Program (Option JSString) := do
  validateStringOption r (← get options property) mismatch allowed fallback

namespace Normalization
open Grammar.Normalization

inductive Form where
  | nfc | nfd | nfkc | nfkd
  deriving DecidableEq

def Form.name : Form → JSString
  | .nfc => lit "NFC"
  | .nfd => lit "NFD"
  | .nfkc => lit "NFKC"
  | .nfkd => lit "NFKD"

def forms : List Form := [.nfc,.nfd,.nfkc,.nfkd]

def Form.compatible : Form → Bool
  | .nfkc | .nfkd => true
  | .nfc | .nfd => false

def Form.composed : Form → Bool
  | .nfc | .nfkc => true
  | .nfd | .nfkd => false

/-- Unicode 18 §3.12.2. U+11A7 is the base for the trailing index,
and index zero denotes absence of the trailing jamo. -/
def hangulParts (p : CodePoint) : List CodePoint :=
  if h : 0xac00 ≤ p.val ∧ p.val < 0xd7a4 then
    let i := p.val - 0xac00
    let l : CodePoint := ⟨0x1100 + i / 588, by omega⟩
    let v : CodePoint := ⟨0x1161 + (i % 588) / 28, by omega⟩
    let t : CodePoint := ⟨0x11a7 + i % 28, by omega⟩
    if i % 28 = 0 then [l,v] else [l,v,t]
  else [p]

/-- Unicode 18 §3.12.3. Compose L with V, or a syllable lacking a final
consonant with a trailing consonant. -/
def hangulPair (a b : CodePoint) : Option CodePoint :=
  if h : 0x1100 ≤ a.val ∧ a.val < 0x1113 ∧ 0x1161 ≤ b.val ∧ b.val < 0x1176 then
    some ⟨0xac00 + (a.val - 0x1100) * 588 + (b.val - 0x1161) * 28,by omega⟩
  else if h : 0xac00 ≤ a.val ∧ a.val < 0xd7a4 ∧ (a.val - 0xac00) % 28 = 0 ∧
      0x11a7 < b.val ∧ b.val < 0x11c3 then
    some ⟨a.val + (b.val - 0x11a7),by omega⟩
  else none

/- The input is a finite tree of direct UCD decomposition mappings.
The choice of form is made at each node, including nested mappings. -/
mutual
def expand (compat : Bool) (tree : Mapping) : List CodePoint :=
  match tree with
  | .point p => hangulParts p
  | .mapped p onlyCompat parts =>
    if onlyCompat && !compat then [p] else expandList compat parts
termination_by structural tree

def expandList (compat : Bool) (trees : List Mapping) : List CodePoint :=
  match trees with
  | [] => []
  | x :: xs => expand compat x ++ expandList compat xs
termination_by structural trees
end

/-- Insert in reverse output order. A mark moves left past strictly larger
classes only. A starter never moves and equal classes keep their order. -/
def insertMark (p : CodePoint) : List CodePoint → List CodePoint
  | [] => [p]
  | x :: xs =>
    if 0 < ccc p ∧ ccc p < ccc x then x :: insertMark p xs
    else p :: x :: xs

def canonicalOrder (xs : List CodePoint) : List CodePoint :=
  (xs.foldl (fun rev p => insertMark p rev) []).reverse

def decompose (compat : Bool) (xs : List CodePoint) : List CodePoint :=
  canonicalOrder (xs.flatMap fun p => expand compat (decomposition p))

/-- The composition table omits every Full_Composition_Exclusion. -/
def primaryComposite (a b : CodePoint) : Option CodePoint :=
  match hangulPair a b with
  | some p => some p
  | none => composition a b

structure Composition where
  finishedRev : List CodePoint := []
  starter : Option CodePoint := none
  marksRev : List CodePoint := []

def Composition.outputRev (s : Composition) : List CodePoint :=
  s.marksRev ++ s.starter.toList ++ s.finishedRev

/-- Unicode 18 D115. Intervening marks are in canonical order, so the
last remaining mark determines whether a composition is blocked. -/
def unblocked (marksRev : List CodePoint) (p : CodePoint) : Bool :=
  match marksRev with
  | [] => true
  | q :: _ => decide (0 < ccc q ∧ ccc q < ccc p)

def composeStep (s : Composition) (p : CodePoint) : Composition := Id.run do
  if let some a := s.starter then
    if unblocked s.marksRev p then
      if let some composite := primaryComposite a p then
        return {s with starter := some composite}
  if ccc p = 0 then return {finishedRev := s.outputRev, starter := some p}
  return {s with marksRev := p :: s.marksRev}

def compose (xs : List CodePoint) : List CodePoint :=
  (xs.foldl composeStep {}).outputRev.reverse

def normalizePoints (form : Form) (xs : List CodePoint) : List CodePoint :=
  let ds := decompose form.compatible xs
  if form.composed then compose ds else ds

def normalizeUnits (form : Form) (s : JSString) : Units :=
  (normalizePoints form (UTF16.stringToCodePoints s)).flatMap UTF16.encode

end Normalization

def normalize (r : Realm) (recv form : Value) : Program Value := do
  let s ← StringFn.coerce r recv
  let name ← validateStringOption r form .coerce (some (Normalization.forms.map (·.name)))
    (.string (lit "NFC"))
  let selected ← required (Normalization.forms.find? (fun f => some f.name == name))
  return .string (← buildString (Normalization.normalizeUnits selected s))

end Ecma262.Runtime

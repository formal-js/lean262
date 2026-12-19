module

public import Ecma262.RegExp.Reader.Escape.Empty

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar Forests

namespace Respell

/-- A second strategy, independent of whether a delimiter occurs
inside a class, uses hexadecimal escapes for all five special points.
Respect pre-existing escape pairs when replacing the second point. -/
def hexadecimal (u : Unit16) : Option Units :=
  match u.val with
  | 47 | 10 | 13 => some (Escape.byteEscape u.val)
  | 8232 | 8233 => some (Escape.unicodeEscape u)
  | _ => none

def uniform : Units → Units
  | [] => []
  | [u] => (hexadecimal u).getD [u]
  | u :: v :: rest =>
    if u.val = 92 then (hexadecimal v).getD [u,v] ++ uniform rest
    else (hexadecimal u).getD [u] ++ uniform (v :: rest)

/-- Pointwise escaping keeps the entire original pattern structure.
Both suggestions are unit lists until the length has been checked. -/
def pointwise (source : JSString) : List JSString :=
  source :: if source.val.isEmpty then [emptyGroup]
    else [propose false source.val,uniform source.val].filterMap fromUnits

/-- A run is a spelling suggestion only. In particular, a sequence of
identical units could instead have parsed as repeated metacharacters.
The compiler checks both original and proposed trees. -/
def runSpelling (u : Unit16) (n : Nat) : Units :=
  (special u).getD (Escape.unicodeEscape u) ++ [123] ++ digits decimal n ++ [125]

def compressed (source : JSString) : List JSString :=
  let u := source.val.headD 0
  if !source.val.isEmpty && source.val.all (· == u) then
    (fromUnits (runSpelling u source.val.length)).toList
  else []

/-- Keep the display spelling chosen by this heap whenever possible.
Compression is considered only after the unchanged and pointwise forms. -/
def candidates (source : JSString) : Option JSString → List JSString
  | some prior => [prior]
  | none => pointwise source ++ compressed source

def chooseDisplay (slots : Slots) (fastFuel : Nat) (prior : Option JSString) :
    Choice (fun s => s ∈ candidates slots.source prior ∧ Ready slots ∧ CanDisplay slots s) :=
  match ready slots fastFuel with
  | .isFalse no => .absent (fun ⟨_,_,ok,_⟩ => no ok)
  | .isTrue ok =>
    match resolve (choose (CanDisplay slots)
        (fun s => .ok (canDisplay slots s fastFuel ok)) (candidates slots.source prior)) with
    | .found s h => .found s ⟨h.1,ok,h.2⟩
    | .absent no => .absent (fun ⟨s,mem,_,good⟩ => no ⟨s,mem,good⟩)

end Respell

open Respell

/-- The chart budget is an optimization only. A miss excludes every
structural certificate for the proposals, not all observationally
equivalent regular expressions. -/
def displayPattern (slots : Slots) (fastFuel : Nat := 200000) (prior : Option JSString := none) :
    Option {s : JSString // EscapePattern slots s} :=
  match chooseDisplay slots fastFuel prior with
  | .found s h => some ⟨s,h.2.2.sound h.2.1⟩
  | .absent _ => none

theorem displayPattern_iff (slots : Slots) (fastFuel : Nat) (prior : Option JSString) :
    (displayPattern slots fastFuel prior).isSome = true ↔
      Ready slots ∧ ∃ s ∈ candidates slots.source prior, CanDisplay slots s := by
  unfold displayPattern
  split
  · rename_i out h _
    exact ⟨fun _ => ⟨h.2.1,out,h.1,h.2.2⟩,fun _ => rfl⟩
  · rename_i no _
    exact ⟨by intro h; contradiction,fun ⟨ok,s,mem,good⟩ => (no ⟨s,mem,ok,good⟩).elim⟩

/-- Changing the optimization budget cannot influence the selected
spelling. Both decision procedures are proof-independent. -/
theorem displayPattern_budget (slots : Slots) (first second : Nat) (prior : Option JSString) :
    displayPattern slots first prior = displayPattern slots second prior := by
  have h₁ : ready slots first = ready slots second := Subsingleton.elim ..
  have h₂ : (fun s => canDisplay slots s first) = (fun s => canDisplay slots s second) :=
    funext fun _ => funext fun _ => Subsingleton.elim ..
  unfold displayPattern chooseDisplay
  simp only [h₁,congrFun h₂]

theorem displayPattern_stable (slots : Slots) (fastFuel : Nat) (prior : JSString)
    {s : JSString} (found : (displayPattern slots fastFuel (some prior)).map Subtype.val = some s) :
    s = prior := by
  unfold displayPattern at found
  split at found
  · rename_i out h _
    have : out = prior := List.mem_singleton.mp h.1
    exact (Option.some.inj found).symm.trans this
  · contradiction

/-- On a directly printable source, every semantically possible result
implies success. No shape hypothesis, budget, or uniqueness of the
original parse is necessary. -/
theorem displayPattern_complete_literal (slots : Slots) (fastFuel : Nat)
    (printable : Escape.literal slots.source slots.flags) :
    (displayPattern slots fastFuel none).isSome = true ↔ ∃ s, EscapePattern slots s := by
  constructor
  · intro h
    obtain ⟨answer,_⟩ := Option.isSome_iff_exists.mp h
    exact ⟨answer.val,answer.property⟩
  · rintro ⟨_,ok⟩
    have good := Ready.necessary ok
    exact (displayPattern_iff ..).mpr ⟨good,_,List.mem_cons_self,CanDisplay.identity good printable⟩

theorem displayPattern_body (slots : Slots) (fastFuel : Nat)
    (body : Printable.Body (UTF16.stringToCodePoints slots.source)) :
    (displayPattern slots fastFuel none).isSome = true ↔ Ready slots := by
  rw [displayPattern_iff]
  exact ⟨And.left,fun ok => ⟨ok,_,List.mem_cons_self,CanDisplay.identity ok
    (Printable.lexical body ok.flags)⟩⟩

theorem displayPattern_empty (slots : Slots) (fastFuel : Nat)
    (source : slots.source = JSString.empty) :
    (displayPattern slots fastFuel none).isSome = true ↔ Ready slots := by
  rw [displayPattern_iff]
  exact ⟨And.left,fun ok => ⟨ok,emptyGroup,by rw [source]; exact .tail _ (.head _),
    canDisplay_empty ok source⟩⟩

end Ecma262.RegExp.Reader

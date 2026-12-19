import Ecma262.Runtime.RegExpResults
import Checks.RegExpStatic

namespace Checks.RegExpResults
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpResults Ecma262.RegExp
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ : Heap}
  {arr groups pair : ObjectId}

def sample : JSString := ⟨[120,0xD83D,0xDE00,121],by decide⟩

theorem utf16_match :
    getMatchString sample ⟨1,3⟩ = .done ⟨[0xD83D,0xDE00],by decide⟩ ∧
    getMatchString sample ⟨2,3⟩ = .done ⟨[0xDE00],by decide⟩ ∧
    getMatchString sample ⟨4,4⟩ = .done JSString.empty := ⟨rfl,rfl,rfl⟩

theorem empty_capture (s : JSString) (i : Nat) (valid : i ≤ s.val.length) :
    getMatchString s ⟨i,i⟩ = .done JSString.empty := by
  have bounds : matchBounds s ⟨i,i⟩ = true := by simp [matchBounds,valid]
  have short : StringFn.interval s i i = JSString.empty := by
    apply Subtype.ext
    simp [StringFn.interval, JSString.empty]
  simp [getMatchString,bounds,short,Program.done,pure]

theorem decoded_duplicate_names :
    resultCaptureNames RegExpStatic.separate = some [some (lit "x"),some (lit "x")] := by decide

theorem unnamed_capture :
    resultCaptureNames (Grammar.root RegExpStatic.parsed) = some [none] := by decide

theorem duplicate_not_participating (n : JSString) (seen : List JSString) (h : n ∈ seen) :
    selectGroup seen (some n) false = some (seen,none) := by
  simp [selectGroup,h,guard]

theorem no_double_participation (n : JSString) (seen : List JSString) (h : n ∈ seen) :
    selectGroup seen (some n) true = none := by
  simp [selectGroup,h,guard]

theorem first_participant (n : JSString) (seen : List JSString) (h : n ∉ seen) :
    selectGroup seen (some n) true = some (seen ++ [n],some n) ∧
    selectGroup seen (some n) false = some (seen,some n) := by
  simp [selectGroup,h]

theorem zero : Number.ToString (Number.ofInt 0) decimal (lit "0") := by rfl

theorem one : Number.ToString (Number.ofInt 1) decimal (lit "1") := by
  rw [show Number.ofInt 1 = Number.one by decide]
  unfold Number.one Number.ToString
  refine ⟨⟨1,1,1⟩,?_,fun _ h => h.1,?_⟩
  · unfold Number.Numeral.represents
    decide
  · unfold Number.Numeral.format
    rw [digits]
    decide

theorem two : Number.ToString (Number.ofInt 2) decimal (lit "2") := by
  rw [show Number.ofInt 2 = .finite false ⟨1024 * 2^52,by decide⟩ by decide]
  unfold Number.ToString
  refine ⟨⟨1,1,2⟩,?_,fun _ h => h.1,?_⟩
  · unfold Number.Numeral.represents
    decide
  · unfold Number.Numeral.format
    rw [digits]
    decide

def define (δ : Dispatch) (obj : ObjectId) (k : Key) (v : Value) (h h' : Heap) : Prop :=
  Executes δ h (.invoke obj (.defineOwn k (dataDescriptor v))) h' (.ok true)

/-- The second disjunct participates. The first undefined entry is
created both on the array and on the null-prototype groups object. -/
theorem later_group_wins
    (a : define δ arr (key "1") .undefined h h₁)
    (b : define δ groups (key "x") .undefined h₁ h₂)
    (c : define δ arr (key "2") (.string (lit "x")) h₂ h₃)
    (d : define δ groups (key "x") (.string (lit "x")) h₃ h₄) :
    Runs δ h (putCaptures sample arr (some groups) [none,some ⟨0,1⟩]
      [some (lit "x"),some (lit "x")]) h₄ (.ok [some (lit "x"),some (lit "x")]) := by
  refine .step (.format one) (.step a (.step b ?_))
  exact .step (.format two) (.step c (.step d .done))

/-- Once the first disjunct participates, no later undefined capture
may overwrite it. The corresponding indices name is omitted too. -/
theorem earlier_group_kept
    (a : define δ arr (key "1") (.string (lit "x")) h h₁)
    (b : define δ groups (key "x") (.string (lit "x")) h₁ h₂)
    (c : define δ arr (key "2") .undefined h₂ h₃) :
    Runs δ h (putCaptures sample arr (some groups) [some ⟨0,1⟩,none]
      [some (lit "x"),some (lit "x")]) h₃ (.ok [some (lit "x"),none]) := by
  refine .step (.format one) (.step a (.step b ?_))
  exact .step (.format two) (.step c .done)

theorem index_pair_identity
    (a : define δ arr (key "1") (.object pair) h h₁)
    (b : define δ groups (key "x") (.object pair) h₁ h₂) :
    Runs δ h (putIndices arr (some groups) [some (lit "x")] 1 (.object pair)) h₂ (.ok ()) :=
  .step (.format one) (.step a (.step b .done))

def array (length : Nat) : Cell :=
  {base := arrayBase (some r.arrayProto) length, flavor := .array}

theorem full_indices
    (fresh : h.objects arr = none)
    (g : define δ arr (key "groups") .undefined (h.set arr (array r 1)) h₁)
    (newPair : h₁.objects pair = none)
    (first : define δ pair (key "0") (.number (Number.ofInt 1)) (h₁.set pair (array r 0)) h₂)
    (last : define δ pair (key "1") (.number (Number.ofInt 3)) h₂ h₃)
    (put : define δ arr (key "0") (.object pair) h₃ h₄) :
    Runs δ h (makeMatchIndicesIndexPairArray r sample [some ⟨1,3⟩] [] false)
      h₄ (.ok arr) := by
  refine .step (.alloc fresh) (.step g (.step (.alloc newPair) ?_))
  refine .step (.format zero) (.step first (.step (.format one) (.step last ?_)))
  exact .step (.format zero) (.step put .done)

def emptyPattern := RegExpStatic.prod .Pattern [RegExpStatic.prod .Disjunction
  [RegExpStatic.prod .Alternative []]]

theorem no_captures
    (fresh : h.objects arr = none)
    (index : define δ arr (key "index") (.number (Number.ofInt 1)) (h.set arr (array r 1)) h₁)
    (input : define δ arr (key "input") (.string sample) h₁ h₂)
    (matched : define δ arr (key "0") (.string JSString.empty) h₂ h₃)
    (g : define δ arr (key "groups") .undefined h₃ h₄) :
    Runs δ h (regExpResultArray r sample 1 ⟨1,[]⟩ emptyPattern false) h₄ (.ok arr) := by
  exact .step (.alloc fresh) (.step index (.step input (.step matched (.step g .done))))

theorem groups_null_prototype
    (fresh : h.objects groups = none)
    (put : define δ arr (key "groups") (.object groups)
      (h.set groups {base := Ordinary.create none}) h₁) :
    Runs δ h (makeGroups arr true) h₁ (.ok (some groups)) :=
  .step (.alloc fresh) (.step put .done)

def assertionPresent : Command α → Prop
  | .resolve none => False
  | _ => True

theorem executes_has_assertion {cmd : Command α} {out : Outcome α}
    (run : Executes δ h cmd h₁ out) : assertionPresent cmd := by
  cases run <;> exact True.intro

/-- The draft asserts that a match record is ordered and in bounds.
A failed assertion cannot produce any outcome, even an exception. -/
theorem no_invalid_substring (s : JSString) (m : MatchRecord)
    (invalid : m.stop < m.start ∨ s.val.length < m.stop) (out : Outcome JSString) :
    ¬Runs δ h (getMatchString s m) h₁ out := by
  have check : matchBounds s m = false := by
    simp only [matchBounds,decide_eq_false_iff_not]
    omega
  intro run
  simp only [getMatchString,check,Bool.false_eq_true,↓reduceIte,required,Program.issue] at run
  cases run with
  | step cmd _ => exact executes_has_assertion cmd

/-- Both UTF-16 positions inside this pair correspond to one logical
character. Converting an empty match there gives its leading boundary. -/
theorem interior_empty_boundary :
    inputIndex (UTF16.scan sample.val) 2 = 1 ∧
    getStringIndex sample 1 = 1 ∧
    matchBounds sample ⟨2,getStringIndex sample 1⟩ = false := by decide

end Checks.RegExpResults

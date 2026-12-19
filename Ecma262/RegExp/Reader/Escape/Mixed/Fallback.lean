module

public import Ecma262.RegExp.Reader.Escape.Mixed.Segments
public import Ecma262.RegExp.Reader.Escape

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar Respell

namespace Respell.Mixed.Segments

/-- A suggestion only. Emit slash and line terminator escapes, protect
literal syntax characters, and retain the code units of other points.
Reparsing below checks the joins between neighboring spellings, including
the possibility of adjacent surrogate code points merging. -/
def letter (x : Nat) : Option Units :=
  if fits : x < 65536 then
    let u : Unit16 := ⟨x,fits⟩
    some ((special u).getD (if SyntaxCharacter.contains [x] then Escape.unicodeEscape u else [u]))
  else if point : x < 1114112 then some (UTF16.encode ⟨x,point⟩)
  else none

def write (r : Run) : Option Units := do
  let atom ← letter r.point
  if r.count = 1 then return atom
  return atom ++ ([123] ++ digits decimal r.count ++ [125])

def compact (runs : List Run) : Option JSString := do
  if runs.isEmpty then return emptyGroup
  let outputs ← runs.mapM write
  fromUnits outputs.flatten

def propose (runs : List Run) : Option JSString → Option JSString
  | none => compact runs
  | some prior => some prior

def Same (slots : Slots) (runs : List Run) (candidate : Node) : Prop :=
  table slots.annexB candidate = some runs ∧
    countLeftCapturingParensWithin slots.pattern = countLeftCapturingParensWithin candidate ∧
    captureNames slots.pattern = captureNames candidate

instance (slots : Slots) (runs : List Run) (candidate : Node) : Decidable (Same slots runs candidate) :=
  by unfold Same; infer_instance

def Checks (slots : Slots) (runs : List Run) (s : JSString) : Prop :=
  Escape.literal s slots.flags ∧ ∃ candidate, Escape.parses slots s candidate ∧ Same slots runs candidate

theorem Checks.sound {slots : Slots} {runs : List Run} {s : JSString} (ok : Ready slots)
    (old : table slots.annexB slots.pattern = some runs) (cert : Checks slots runs s) :
    EscapePattern slots s := by
  obtain ⟨lexical,candidate,parsed,e,count,names⟩ := cert
  obtain ⟨fn,compiled⟩ := ok.compiled
  obtain ⟨ns,named⟩ := ok.named
  refine ⟨ok.flags,ok.parsed,lexical,candidate,parsed,⟨fn,compiled,?_⟩,ns,named,names.symm.trans named⟩
  rw [← sameRecord slots candidate count,← agree _ old e]
  exact compiled

def check (slots : Slots) (runs : List Run) (s : JSString) (budget : Nat) :
    Decidable (Checks slots runs s) :=
  match literal s slots.flags budget with
  | .isFalse denied => .isFalse (fun cert => denied cert.1)
  | .isTrue lex =>
    match matching slots s (fun tree => decide (Same slots runs tree)) budget with
    | .found tree h => .isTrue ⟨lex,tree,h.1,of_decide_eq_true h.2⟩
    | .absent no => .isFalse (fun ⟨_,tree,parsed,same⟩ => no ⟨tree,parsed,decide_eq_true same⟩)

def fallback (slots : Slots) (budget : Nat) (prior : Option JSString) :
    Option {s : JSString // EscapePattern slots s} :=
  match old : table slots.annexB slots.pattern with
  | none => none
  | some runs =>
    match propose runs prior with
    | none => none
    | some s =>
      match ready slots budget with
      | .isFalse _ => none
      | .isTrue ok =>
        match check slots runs s budget with
        | .isFalse _ => none
        | .isTrue cert => some ⟨s,cert.sound ok old⟩

theorem fallback_iff (slots : Slots) (budget : Nat) (prior : Option JSString) (out : JSString) :
    (fallback slots budget prior).map Subtype.val = some out ↔
      Ready slots ∧ ∃ runs, table slots.annexB slots.pattern = some runs ∧
        propose runs prior = some out ∧ Checks slots runs out := by
  unfold fallback
  split
  · rename_i eq; simp [eq]
  · rename_i runs eq
    split
    · rename_i no
      simp [eq,no]
    · rename_i s candidate
      split
      · rename_i invalid _
        simp [invalid]
      · rename_i valid _
        split
        · rename_i bad _
          simp [eq,valid,candidate]
          rintro rfl
          exact bad
        · rename_i cert _
          simp [eq,valid,candidate]
          rintro rfl
          exact cert

theorem fallback_budget (slots : Slots) (first second : Nat) (prior : Option JSString) :
    fallback slots first prior = fallback slots second prior := by
  have h : ready slots first = ready slots second := Subsingleton.elim ..
  have d : (fun runs out => check slots runs out first) =
      (fun runs out => check slots runs out second) := funext fun _ => funext fun _ => Subsingleton.elim ..
  unfold fallback
  simp only [h,congrFun (congrFun d _)]

end Respell.Mixed.Segments

open Respell.Mixed.Segments

/-- Retain the existing display choices, and on failure also consider a
concatenation of exact literal runs. A cached spelling must pass either
the original checker or the new literal-run equivalence proof. -/
def displayOrCompact (slots : Slots) (fastFuel : Nat := 200000) (prior : Option JSString := none) :
    Option {s : JSString // EscapePattern slots s} :=
  match displayPattern slots fastFuel prior with
  | some answer => some answer
  | none => fallback slots fastFuel prior

theorem displayOrCompact_stable (slots : Slots) (fastFuel : Nat) (prior : JSString)
    {s : JSString} (found : (displayOrCompact slots fastFuel (some prior)).map Subtype.val = some s) :
    s = prior := by
  unfold displayOrCompact at found
  split at found
  · rename_i ok
    exact displayPattern_stable slots fastFuel prior (by rw [ok];exact found)
  · obtain ⟨_,_,_,out,_⟩ := (fallback_iff ..).mp found
    exact (Option.some.inj out).symm

theorem displayOrCompact_budget (slots : Slots) (first second : Nat) (prior : Option JSString) :
    displayOrCompact slots first prior = displayOrCompact slots second prior := by
  rw [displayOrCompact,displayOrCompact,displayPattern_budget slots first second,
    fallback_budget slots first second]

theorem displayOrCompact_of_display {slots : Slots} {budget : Nat} {prior : Option JSString}
    {out : JSString} (pass : (displayPattern slots budget prior).map Subtype.val = some out) :
    (displayOrCompact slots budget prior).map Subtype.val = some out := by
  rw [displayOrCompact]
  split
  · rename_i eq; rw [eq] at pass; exact pass
  · rename_i eq; rw [eq] at pass; contradiction

theorem displayOrCompact_iff (slots : Slots) (budget : Nat) (prior : Option JSString) :
    (displayOrCompact slots budget prior).isSome = true ↔ Ready slots ∧
      ((∃ s ∈ candidates slots.source prior, CanDisplay slots s) ∨
        ∃ runs s, table slots.annexB slots.pattern = some runs ∧
          Mixed.Segments.propose runs prior = some s ∧ Checks slots runs s) := by
  have iff := displayPattern_iff slots budget prior
  unfold displayOrCompact
  split
  · rename_i eq
    have pass := iff.mp (by rw [eq];rfl)
    exact ⟨fun _ => ⟨pass.1,.inl pass.2⟩,fun _ => rfl⟩
  · rename_i eq
    constructor
    · intro h
      obtain ⟨out,answer⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨ok,runs,e,s,c⟩ := (fallback_iff slots budget prior out.val).mp (by rw [answer];rfl)
      exact ⟨ok,.inr ⟨runs,_,e,s,c⟩⟩
    · rintro ⟨ok,old|⟨runs,s,e,prop,cert⟩⟩
      · have pass := iff.mpr ⟨ok,old⟩
        rw [eq] at pass;contradiction
      · have pass := (fallback_iff slots budget prior s).mpr ⟨ok,runs,e,prop,cert⟩
        exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)

/-- Returning a fresh spelling now implies that the same spelling is
certifiable later for these slots at any optimization budget. -/
theorem displayOrCompact_reuse (slots : Slots) (budget next : Nat) {s : JSString}
    (found : (displayOrCompact slots budget).map Subtype.val = some s) :
    (displayOrCompact slots next (some s)).map Subtype.val = some s := by
  have yes : (displayOrCompact slots next (some s)).isSome = true := by
    apply (displayOrCompact_iff ..).mpr
    unfold displayOrCompact at found
    split at found
    · rename_i answer eq
      cases Option.some.inj found
      unfold displayPattern at eq
      split at eq
      · rename_i answer' proof _
        cases Option.some.inj eq
        exact ⟨proof.2.1,.inl ⟨_,.head _,proof.2.2⟩⟩
      · contradiction
    · obtain ⟨ok,runs,eq,_,cert⟩ := (fallback_iff ..).mp found
      exact ⟨ok,.inr ⟨runs,s,eq,rfl,cert⟩⟩
  obtain ⟨out,eq⟩ := Option.isSome_iff_exists.mp yes
  have h := displayOrCompact_stable slots next s (s := out.val) (by rw [eq];rfl)
  rw [eq]
  exact congrArg some h

end Ecma262.RegExp.Reader

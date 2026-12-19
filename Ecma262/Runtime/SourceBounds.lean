module

public import Ecma262.Runtime.SourceBounds.Translation
public import Ecma262.Runtime.SourceRejection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceBounds
open Grammar JSONScript SourceCode Conformance

/-- The generated Script parse and the unbounded lexical result exist
at every length. The string value fits precisely for n < 2^53, even
though the source additionally includes delimiters and punctuation. -/
theorem literal (n : Nat) (f : Features) (core : f.annexB = false) :
    ∃ p : Quotation n, Accepted .script f (source n) (tree p) ∧
      stringUnits (root p) = some (letters n) ∧
      (∀ s, validString s (root p)) ∧
      ((∃ s, stringSV (root p) = some s ∧ s.val = letters n) ↔ n < 2^53) := by
  obtain ⟨p,decoded,valid⟩ := Quoted.parse (plainBody n) {}
  change Quotation n at p
  refine ⟨p,accepted p valid f core,decoded,valid,?_⟩
  constructor
  · rintro ⟨s,_,exactValue⟩
    have bound := s.property
    rwa [exactValue,letters,List.length_replicate] at bound
  · intro small
    have bound : (letters n).length < 2^53 := by simpa [letters]
    exact ⟨⟨letters n,bound⟩,by rw [sv decoded,fromUnits,dite_eq_left bound],rfl⟩

/-- Parsing and storage of the exact generated Script do not need SV.
The current parser also translates at this point, so this theorem
covers that additional implementation step for every n. -/
theorem stored (p : Profile) (core : p.realm.browser = false) (n : Nat)
    (h : Heap) (host : Option Nat) {id : Nat} (fresh : h.scripts id = none) :
    ∃ q : Quotation n, Accepted .script p.features (source n) (tree q) ∧
      ScriptSyntax.translatedScript p.realm p.opts {annexB := p.realm.browser} (tree q) =
        .ok (body n) ∧
      ∃ after, Runs p.dispatch h (parseScript p.realm (.points (source n)) host p.opts)
          after (.ok (.ok id)) ∧
        after.scripts id = some ⟨p.realm,tree q,host⟩ := by
  obtain ⟨q,ok,decoded,valid,_⟩ := literal n p.features core
  have translatedHere := translated (r := p.realm) (opts := p.opts) q decoded valid
    {annexB := p.realm.browser}
  exact ⟨q,ok,translatedHere,SourceRejection.scriptStored ok translatedHere fresh⟩

theorem available {n : Nat} (small : n < 2^53) :
    ∃ s : JSString, s.val = letters n ∧ literalProgram n = .done (.string s) := by
  have bound : (letters n).length < 2^53 := by simpa [letters]
  exact ⟨⟨letters n,bound⟩,rfl,by rw [literalProgram,programOf,fromUnits,dite_eq_left bound]⟩

theorem unavailable {n : Nat} (large : 2^53 ≤ n) :
    literalProgram n = required none := by
  simp [literalProgram,programOf,fromUnits,letters,Nat.not_lt.mpr large]

private def Possible : {α : Type} → Command α → Outcome α → Prop
  | _, .resolve none, _ => False
  | _, .newObject _, .error _ => False
  | _, _, _ => True

private theorem possible {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd h' out) : Possible cmd out := by
  cases step <;> exact True.intro

/-- Translation and evaluation of any decodable StringLiteral in its
actual strictness mode. Every possible run returns precisely those
units, in the original heap. Existence requires the String bound. -/
theorem evaluation_iff {units : Units} (r : Realm) (cfg : Config) (t : Token)
    (p : Parse c .StringLiteral [] (input t.text))
    (decoded : stringUnits (root p) = some units)
    (valid : validString cfg.strict (root p)) :
    ∃ e : Syntax.Expr,
      Syntax.token r cfg .StringLiteral (.token .StringLiteral t [root p]) = .ok (.expression e) ∧
      ∀ δ h after out, Runs δ h (e.eval r) after out ↔
        ∃ s : JSString, s.val = units ∧ after = h ∧ out = .ok (.value (.string s)) := by
  refine ⟨{code := codeOf units},string_program cfg t p decoded valid,?_⟩
  intro δ h after out
  change Runs δ h ((codeOf units).denote r) after out ↔ _
  rw [codeOf_eval]
  unfold programOf fromUnits
  by_cases bound : units.length < 2^53
  · rw [dite_eq_left bound]
    constructor
    · intro run
      cases run
      exact ⟨⟨units,bound⟩,rfl,rfl,rfl⟩
    · rintro ⟨s,eq,rfl,rfl⟩
      subst units
      exact .done
  · rw [dite_eq_right bound]
    constructor
    · intro run
      cases run with
      | step step _ => exact False.elim (possible step)
    · rintro ⟨s,eq,_,_⟩
      exact False.elim (bound (eq ▸ s.property))

/-- No ordinary result and no synthesized exception for a missing
String value. The stuck command occurs only if Evaluation reaches it. -/
theorem no_evaluation {n : Nat} (large : 2^53 ≤ n)
    (δ : Dispatch) (h h' : Heap) (out : Outcome Operand) :
    ¬ Runs δ h (({code := literalCode n} : Syntax.Expr).eval r) h' out := by
  change ¬ Runs δ h ((literalCode n).denote r) h' out
  rw [literalCode,codeOf_eval,← literalProgram,unavailable large]
  intro run
  cases run with
  | step cmd _ => exact possible cmd

private theorem blocked {k : Outcome Value → Program α}
    (run : Runs δ h (.step (.resolve none) k) h' out) : False := by
  cases run with
  | step cmd _ => exact possible cmd

theorem no_body_evaluation {n : Nat} (large : 2^53 ≤ n) (r : Realm)
    (δ : Dispatch) (h h' : Heap) (out : Outcome Completion) :
    ¬ Runs δ h ((body n).run r) h' out := by
  rw [body_run]
  unfold one
  rw [literalCode,codeOf_eval,← literalProgram,unavailable large]
  intro run
  cases run with
  | step cmd tail =>
    rename_i mid response
    cases response with
    | error => exact possible cmd
    | ok => exact blocked tail

end Ecma262.Runtime.SourceBounds

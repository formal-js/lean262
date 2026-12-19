module

public import Ecma262.RegExp.Reader.Escape.LeafProperty

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

/-- Flag requirements for the two class grammars. A range uses the
Unicode parameter to exclude Annex B's alternative treatment. String
disjunctions and all nested set operations require UnicodeSets mode. -/
def flagsOK (v u sets : Bool) : NT → Bool
  | .Pattern | .Disjunction | .Alternative | .Term | .Assertion | .Atom
  | .CharacterClass | .ClassContents => u && (sets == v)
  | .NonemptyClassRanges | .NonemptyClassRangesNoDash => u && !v
  | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction
  | .ClassSetRange | .ClassSetOperand | .NestedClass | .ClassStringDisjunction
  | .ClassStringDisjunctionContents | .ClassString | .NonEmptyClassString
  | .ClassSetCharacter => v
  | _ => true

def pairEnv (u sets : Bool) : Env := fun p => if p = .UnicodeMode then u else sets

def route (v u sets : Bool) : Atom → Bool
  | .call nt args =>
      let e := bindArgs {} (pairEnv u sets) args
      role nt != .unknown && flagsOK v (e .UnicodeMode) (e .UnicodeSetsMode) nt
  | .opt a => route v u sets a
  | .token .. => false
  | _ => true

variable {nt : NT} {r : Rule} {c : Config} {ρ : Env} {v u sets : Bool}

def pass (nt : NT) (v u sets : Bool) (r : Rule) :=
  !flagsOK v u sets nt || r.conditions.contains (.UnicodeSetsMode,!sets) ||
    r.rhs.all (route v u sets)

private theorem routes (known : role nt ≠ .unknown) (v u sets : Bool) :
    (productions {} nt).all (pass nt v u sets) = true := by
  unfold role at known
  split at known <;> try contradiction
  all_goals cases v <;> cases u <;> cases sets <;> rfl

theorem forward {args : List Argument}
    (main : (c.annexB && !c.unicodePattern) = false)
    (ok : route v (ρ .UnicodeMode) (ρ .UnicodeSetsMode) (.call nt args))
    (mem : r ∈ productions c nt)
    (on : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b) :
    let e := bindArgs c ρ args
    flagsOK v (e .UnicodeMode) (e .UnicodeSetsMode) nt = true ∧
      r.rhs.all (route v (e .UnicodeMode) (e .UnicodeSetsMode)) := by
  let e := bindArgs c ρ args
  have u : bindArgs {} (pairEnv (ρ .UnicodeMode) (ρ .UnicodeSetsMode)) args .UnicodeMode =
      e .UnicodeMode := by unfold e bindArgs; split <;> rfl
  have s : bindArgs {} (pairEnv (ρ .UnicodeMode) (ρ .UnicodeSetsMode)) args .UnicodeSetsMode =
      e .UnicodeSetsMode := by unfold e bindArgs; split <;> rfl
  obtain ⟨known,yes⟩ := Bool.and_eq_true_iff.mp ok
  rw [u,s] at yes
  have k : role nt ≠ .unknown := by simpa using known
  rw [main_rules main k] at mem
  have accepted := List.all_eq_true.mp (routes k v (e .UnicodeMode) (e .UnicodeSetsMode)) r mem
  have agree : (.UnicodeSetsMode,!e .UnicodeSetsMode) ∉ r.conditions := by
    intro m
    have bad : e .UnicodeSetsMode = !e .UnicodeSetsMode := on _ _ m
    cases h : e .UnicodeSetsMode <;> rw [h] at bad <;> contradiction
  exact ⟨yes,by simpa [pass,yes,agree] using accepted⟩

end Ecma262.RegExp.Reader.Leaf

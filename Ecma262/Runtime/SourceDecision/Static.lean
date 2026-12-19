module

public import Ecma262.Runtime.SourceRejection
public import Ecma262.RegExp.Reader

@[expose] public section

namespace Ecma262.Runtime.SourceDecision
open Grammar SourceCode Conformance

/-- A malformed node is neither a valid literal nor an ECMAScript early
error. Keep that distinction when deciding predicates on arbitrary trees. -/
def literal (annex : Bool) (budget : Nat) (node : Node) : Option Bool :=
  match RegExp.Reader.totalLiteralValid annex node budget with
  | .error _ => none
  | .ok (.inl _) => some true
  | .ok (.inr _) => some false

theorem literal_iff (annex : Bool) (budget : Nat) (node : Node) :
    (literal annex budget node = some true ↔ RegExp.isValidRegularExpressionLiteral annex node) ∧
    (literal annex budget node = some false ↔ RegExp.literalEarlyError annex node) := by
  unfold literal
  have error (why) (err : RegExp.Reader.totalLiteralValid annex node budget = .error why) :
      RegExp.readable node ≠ true := by
    unfold RegExp.Reader.totalLiteralValid RegExp.Reader.validateLiteral at err
    intro ok
    unfold RegExp.readable at ok
    split at err
    · rename_i eq
      simp [eq] at ok
    · rename_i b f eq
      split at err
      · rename_i flags
        split at err
        · simp only [Except.bind,Bind.bind] at err
          split at err <;> cases err
        · rename_i out
          simp [eq,flags,out] at ok
      · cases err
  cases eq : RegExp.Reader.totalLiteralValid annex node budget with
  | error why =>
    have no := error why eq
    exact ⟨⟨by simp,fun h => False.elim (no (RegExp.readable_valid h))⟩,
      ⟨by simp,fun h => False.elim (no (RegExp.readable_error h))⟩⟩
  | ok x =>
    cases x with
    | inl valid =>
      have opposite := RegExp.literal_error_iff annex (RegExp.readable_valid valid.down)
      simp [opposite,valid.down]
    | inr bad => simp [RegExp.literal_disjoint annex bad.down,bad.down]

def passes (entry : Entry) (features : Features) (budget : Nat) (tree : Node) : Bool :=
  (check entry features tree).isOk &&
    (regularExpressions tree).all (fun n => literal features.annexB budget n == some true)

def fails (entry : Entry) (features : Features) (budget : Nat) (tree : Node) : Bool :=
  (match check entry features tree with | .error .syntaxError => true | _ => false) ||
    (regularExpressions tree).any (fun n => literal features.annexB budget n == some false)

theorem passes_iff (entry : Entry) (features : Features) (budget : Nat) (src : Source) (tree : Node) :
    ASI.RefinedText (entry.config features) entry.goal [] src tree ∧
      passes entry features budget tree = true ↔ Accepted entry features src tree := by
  have unit (result : ModuleResult Unit) : result.isOk = true ↔ result = .ok () := by
    cases result with
    | ok u => cases u; simp [Except.isOk,Except.toBool]
    | error => simp [Except.isOk,Except.toBool]
  simp only [passes,Bool.and_eq_true_iff,unit,List.all_eq_true,beq_iff_eq,(literal_iff ..).1]
  constructor
  · rintro ⟨parsed,checks,lits⟩
    exact SourceSuccess.accepted parsed checks (SourceSuccess.pattern_coverage lits)
  · intro ok
    exact ⟨ok.parsed,ok.errors,SourceRejection.patterns_checked ok.patterns.2⟩

theorem fails_iff (entry : Entry) (features : Features) (budget : Nat) (tree : Node) :
    fails entry features budget tree = true ↔
      check entry features tree = .error .syntaxError ∨
      ∃ l ∈ regularExpressions tree, RegExp.literalEarlyError features.annexB l := by
  simp only [fails,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,(literal_iff ..).2]
  cases check entry features tree with
  | ok => simp
  | error err => cases err <;> simp

end Ecma262.Runtime.SourceDecision

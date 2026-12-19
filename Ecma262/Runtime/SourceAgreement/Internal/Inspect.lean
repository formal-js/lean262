module

public import Ecma262.Runtime.SourceAgreement.Internal.Answers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Internal
open Grammar SourceCode SourceDecision

variable {entry : Entry} {f : Features} {src : Source} {compile : Node → Except ε α}

/-- An early error on the same source cannot coexist with a successful
acceptance. Neither of the resource-limit cases is an early error. -/
private theorem no_conflict (h : Fixed) (good : Accepted entry f src t)
    (parsed : Parsed entry f src u)
    (bad : check entry f u = .error .syntaxError ∨
      ∃ l ∈ Conformance.regularExpressions u, RegExp.literalEarlyError f.annexB l) : False := by
  obtain ⟨ordinary,lits⟩ := agreement h _ _ _ good parsed
  rcases bad with k|⟨_,m,k⟩
  · exact ordinary k
  · exact lits _ m k

/-- All five constructors are compared, including the distinction
between a definite Syntax Error and a failed check with no rejection. -/
theorem results (h : Fixed) : Subsingleton (SourceDecision.Result entry f src compile) := by
  constructor
  intro x y
  cases x with
  | conflict _ _ good parsed bad => exact (no_conflict h good parsed bad).elim
  | verified _ ok complete =>
    cases y with
    | verified _ other _ => cases tree h ok.parsed other.parsed;rfl
    | gap _ accepted missing => exact (missing (complete.2 accepted)).elim
    | rejectedSource no _ | unresolved _ _ no _ => exact (no _ ok).elim
    | conflict _ _ good parsed bad => exact (no_conflict h good parsed bad).elim
  | gap _ ok missing =>
    cases y with
    | gap _ other _ => cases tree h ok.parsed other.parsed;rfl
    | verified _ _ complete => exact (missing (complete.2 ok)).elim
    | rejectedSource no _ | unresolved _ _ no _ => exact (no _ ok).elim
    | conflict _ _ good parsed bad => exact (no_conflict h good parsed bad).elim
  | rejectedSource no bad =>
    cases y with
    | gap _ ok _ | verified _ ok _ => exact (no _ ok).elim
    | rejectedSource => rfl
    | unresolved _ _ _ noError => exact (noError bad).elim
    | conflict _ _ good _ _ => exact (no _ good).elim
  | unresolved _ parsed no noError =>
    cases y with
    | gap _ ok _ | verified _ ok _ => exact (no _ ok).elim
    | rejectedSource _ bad => exact (noError bad).elim
    | unresolved _ other _ _ => cases tree h parsed other;rfl
    | conflict _ _ good _ _ => exact (no _ good).elim

/-- Inspect the first total chart result. After parsing, no query
about static checks or translation enumerates alternative trees. -/
def once (h : Fixed) (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) (budget := 200000) : SourceDecision.Result entry f src compile :=
  let read : Search entry f src := single h (by cases entry <;> rfl) (by cases entry <;> rfl)
    (Chart.totalReadSource (entry.config f) entry.goal [] (by cases entry <;> rfl) src budget)
  match accepts (entry := entry) (f := f) read budget with
  | .no no => declined entry f src compile budget read no
  | .yes t good =>
    if pass : (compile t).isOk then .verified t good (by
      refine ⟨agreement h _ _ _,?_⟩
      intro u ok
      rw [tree h ok.parsed good.parsed]
      exact (ok_iff _).mp pass)
    else .gap t good (fun done => pass ((ok_iff _).mpr done))

theorem once_eq (h : Fixed) (entry : Entry) (f : Features) (src : Source)
    (compile : Node → Except ε α) (a b : Nat) :
    once h entry f src compile a = inspect entry f src compile b :=
  (results h).allEq _ _

end Ecma262.Runtime.SourceAgreement.Internal

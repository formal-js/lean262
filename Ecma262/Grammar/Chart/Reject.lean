module

public import Ecma262.Grammar.Chart.Contextual
public import Ecma262.Grammar.Chart.Insertion
public import Ecma262.Grammar.LexicalAudit

@[expose] public section

namespace Ecma262.Grammar.Chart
open ASI LexicalAudit

variable {c : Config} {goal : NT} {args : List Argument} {ε : Type}
  {before : Stream} {old : Token}

namespace Reject

/-- Every syntactic lookahead involving a slash or right brace stops
before looking past that token. This also covers lookaheads beginning in
a completed sibling production earlier in the prefix. -/
theorem all_iff (syn : syntactic goal = true)
    (special : boundary (old.text.map Fin.val) = true) :
    (∀ suffix, ¬ allowed c goal args before old suffix) ↔ ¬ allowed c goal args before old [] :=
  ⟨fun no => no [],fun no suffix hit => no ((allowed_suffix syn special suffix []).mp hit)⟩

/-- One checked empty-continuation test decides the universal condition.
A negative result carries a real counterexample to universal rejection. -/
def decideAll (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (before : Stream) (old : Token) (special : boundary (old.text.map Fin.val) = true) :
    Except ε (Decidable (∀ suffix, ¬ allowed c goal args before old suffix)) :=
  match tests.allowed before old [] with
  | .error e => .error e
  | .ok (.isTrue yes) => .ok (.isFalse (fun no => no [] yes))
  | .ok (.isFalse no) => .ok (.isTrue ((all_iff syn special).mpr no))

end Reject

/-- Only changed matches are queried by ContextSearch.rescan. For a
spelling outside the boundary class, decline to issue a certificate.
For a boundary spelling propagate a chart failure, even on an insertion
branch, rather than interpreting it as evidence of rejection. -/
def rejectOracle (syn : syntactic goal = true) (tests : PrefixTests c goal args ε) :
    RejectOracle c goal args ε := fun before old =>
  if special : boundary (old.text.map Fin.val) then
    match Reject.decideAll syn tests before old special with
    | .error e => .error e
    | .ok (.isTrue no) => .ok (some ⟨no⟩)
    | .ok (.isFalse _) => .ok none
  else .ok none

namespace Reject

theorem failure_iff (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (special : boundary (old.text.map Fin.val) = true) (e : ε) :
    rejectOracle syn tests before old = .error e ↔ tests.allowed before old [] = .error e := by
  rw [rejectOracle,dite_eq_left special,decideAll]
  cases tests.allowed before old [] with
  | error => simp
  | ok d => cases d <;> simp

/-- The two successful outcomes give dual universal statements, so even
a successful decision against insertion holds for every continuation. -/
theorem exact (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (special : boundary (old.text.map Fin.val) = true)
    (checked : rejectOracle syn tests before old = .ok answer) :
    (answer.isSome = true ↔ ∀ suffix, ¬ allowed c goal args before old suffix) ∧
    (answer = none ↔ ∀ suffix, allowed c goal args before old suffix) := by
  rw [rejectOracle,dite_eq_left special,decideAll] at checked
  cases result : tests.allowed before old [] with
  | error e => rw [result] at checked; contradiction
  | ok d =>
    rw [result] at checked
    cases d with
    | isTrue yes =>
      cases checked
      exact ⟨⟨fun h => by contradiction,fun no => False.elim (no [] yes)⟩,
        ⟨fun _ suffix => (allowed_suffix syn special [] suffix).mp yes,fun _ => rfl⟩⟩
    | isFalse no =>
      cases checked
      exact ⟨⟨fun _ => (all_iff syn special).mpr no, fun _ => rfl⟩,
        ⟨fun h => by contradiction,fun yes => False.elim (no (yes []))⟩⟩

/-- With either an ordinary division or a complete regular expression
in hand, any actual legal continuation forbids a rejection certificate,
even for alternative implementations of the oracle. -/
theorem prevents (oracle : RejectOracle c goal args ε)
    (ok : allowed c goal args before old suffix)
    (checked : oracle before old = .ok answer) : answer = none := by
  cases answer with
  | none => rfl
  | some no => exact False.elim (no.down _ ok)

variable {pending src chunk : Source} {first : Bool}

/-- The old context and longest match are unique for a fixed prefix and
source. Thus when the newly scanned spelling differs, the existential
lookahead condition is equivalent to universal rejection of exactly the
old token, including its original leading trivia. -/
theorem probe_iff (look : ContextSearch.Look c goal args before first src)
    (changed : look.chunk ≠ chunk) :
    lookaheadAtInsertion c goal args before first pending src chunk ↔
      ∀ suffix, ¬ allowed c goal args before (look.token pending) suffix := by
  constructor
  · rintro ⟨r,t,original,rest,ctx,step,_,why⟩
    rw [← lexicalContext.unique look.ctx.property ctx] at step
    obtain ⟨rfl,_⟩ := look.step.unique step
    exact why.resolve_left changed
  · exact fun no => look.probe (.inr no)

theorem supported_iff (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (look : ContextSearch.Look c goal args before first src)
    (changed : look.chunk ≠ chunk)
    (special : boundary (look.chunk.map Fin.val) = true)
    {answer : Option (PLift (∀ suffix, ¬ allowed c goal args before (look.token pending) suffix))}
    (checked : rejectOracle syn tests before (look.token pending) = .ok answer) :
    answer.isSome = true ↔ lookaheadAtInsertion c goal args before first pending src chunk := by
  rw [probe_iff look changed]
  exact (Reject.exact syn tests special checked).1

end Reject
end Ecma262.Grammar.Chart

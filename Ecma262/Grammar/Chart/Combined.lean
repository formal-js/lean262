module

public import Ecma262.Grammar.Chart.Combined.Shared
public import Ecma262.Grammar.Chart.BracePlan
public import Ecma262.Grammar.Chart.Combined.Substitution
public import Ecma262.Grammar.Chart.Failure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Combined
open ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {goal : NT} {args : List Argument} {src : Source} {ts : Stream}

/-- Positive results are self-certifying. Negative results require
checking completeness of the whole chart, including lexical subgoals. -/
inductive Verdict (c : Config) (goal : NT) (args : List Argument) (ts : Stream)
  | yes (parse : Parse c goal args ts)
  | no (empty : ¬ Nonempty (Parse c goal args ts)) (chart : State c)

private theorem absent
    {rows : List (Reply c ⟨goal,bindArgs c (fun _ => false) args,ts⟩)}
    (miss : firstComplete rows = .error .noWitness) :
    ∀ a ∈ rows, a.rest ≠ [] := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [firstComplete] at miss
    split at miss
    · contradiction
    · rename_i nonempty
      intro b mem
      rcases List.mem_cons.mp mem with rfl|more
      · exact nonempty
      · exact ih miss _ more

def verdict (c : Config) (goal : NT) (args : List Argument) (ts : Stream) (fuel : Nat) :
    Except CheckFailure (Verdict c goal args ts) := do
  let q := Query.mk goal (bindArgs c (fun _ => false) args) ts
  let .ok chart := fill c fuel {pending := [.ask q (fun _ => [])]}
    | throw .exhausted
  match found : chart.table.get? q with
  | none => throw .missingRoot
  | some b =>
    match hit : firstComplete (ρ := fun _ => false) (args := args) b.answers with
    | .ok d => return .yes d
    | .error .exhausted => throw .exhausted
    | .error .noWitness =>
      if ok : Verify.closed chart.table then
        return .no (by
          rintro ⟨d⟩
          obtain ⟨a,mem,eq⟩ := Verify.covers ok q b found _ _ _ _ _ rfl d
          exact absent hit a mem eq) chart
      else throw .incomplete

inductive Attempt (data : FastContextual c goal args src)
  | yes (reading : Reading c goal args src)
  | no (blocked : ∀ d : Parse c goal args data.tokens,
      ¬ Steps c goal args [] data.original data.tokens data.marks (roles .other d))

/-- Rejecting the insertion roles of one derivation does not refute
another derivation. The weaker, all-roles test can justify rejection
here. Otherwise leave this branch to the total parser. -/
def screen (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (data : FastContextual c goal args src) (d : Parse c goal args data.tokens) :
    Except CheckFailure (Attempt data) := do
  let old := tests c goal args fuel
  let known := {old with whole := fun xs =>
    if eq : xs = data.tokens then .ok (.isTrue (eq.symm ▸ ⟨d⟩)) else old.whole xs}
  match ← Failure.leaf known (Failure.roleTests c goal args fuel) data.original data.marks with
  | .isTrue _ => throw .incomplete
  | .isFalse no => return .no fun p legal => no (Failure.viable syn p legal)

private def complete (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (data : FastContextual c goal args src) (d : Parse c goal args data.tokens) :
    Except CheckFailure (Attempt data) := do
    match ← insertions (tests c goal args fuel) data.original data.marks d with
    | .isFalse _ => screen syn fuel data d
    | .isTrue steps =>
      match refineTree c (root d) fuel with
      | .error .exhausted => throw .exhausted
      | .error .noWitness => throw .incomplete
      | .ok ⟨tree,refined⟩ => return .yes ⟨restoreSpans data.marks tree,by
          obtain ⟨_,lex⟩ := data.lexed
          exact .parsed lex d steps refined⟩

def inspect (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (data : FastContextual c goal args src) : Except CheckFailure (Attempt data) := do
  match ← verdict c goal args data.tokens fuel with
  | .no empty chart =>
    -- A failed chart on the original tokens may suggest an insertion.
    -- If the suggestion fails, resume the complete guided search.
    unless data.marks.any id do
      let n := data.tokens.length
      let reached := n - Recovery.remaining chart n
      if let some i := Recovery.propose data.original [] reached then
        if let some read := Recovery.repair c goal args syn src fuel 8 data.original i then
          return .yes read
    return .no fun d _ => empty ⟨d⟩
  | .yes d => complete syn fuel data d

def candidate (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (data : FastContextual c goal args src) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  match inspect syn fuel data with
  | .ok (.yes read) => .ok (some read)
  | .ok (.no _) => .ok none
  | .error why => .error why

variable {syn : LexicalAudit.syntactic goal = true} {fuel : Nat}
    {data : FastContextual c goal args src} {hit : Reading c goal args src}

private theorem screen_miss (d : Parse c goal args data.tokens)
    (ok : screen syn fuel data d = .ok (.yes hit)) : False := by
  unfold screen at ok
  simp only [Bind.bind,Except.bind] at ok
  split at ok
  · cases ok
  · split at ok <;> cases ok

private theorem completed_steps {d : Parse c goal args data.tokens}
    (ok : complete syn fuel data d = .ok (.yes hit)) :
    Steps c goal args [] data.original data.tokens data.marks (roles .other d) := by
  unfold complete at ok
  cases h : insertions (tests c goal args fuel) data.original data.marks d with
  | error => simp [h,Bind.bind,Except.bind] at ok
  | ok answer =>
    cases answer with
    | isTrue steps => exact steps
    | isFalse bad =>
      simp only [h,Bind.bind,Except.bind] at ok
      exact (screen_miss d ok).elim

private def Completed (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (answer : Reading c goal args src) : Prop :=
  ∃ (x : FastContextual c goal args src) (d : Parse c goal args x.tokens),
    verdict c goal args x.tokens fuel = .ok (.yes d) ∧
    complete syn fuel x d = .ok (.yes answer)

private theorem recovered {d : Parse c goal args data.tokens}
    (ok : Recovery.certify fuel data d = some hit) :
    complete syn fuel data d = .ok (.yes hit) := by
  unfold Recovery.certify at ok
  unfold complete
  cases q : insertions (tests c goal args fuel) data.original data.marks d with
  | error => simp [q] at ok
  | ok a =>
    cases a with
    | isFalse => simp [q] at ok
    | isTrue yes =>
      cases ref : refineTree c (root d) fuel with
      | error => simp [q,ref] at ok
      | ok tree =>
        cases tree
        simp only [q,ref,Option.some.injEq,pure] at ok
        cases ok
        simp only [Bind.bind,Except.bind,pure,Except.pure]

/-- Recovery and ordinary inspection use the same full chart and
firstComplete. A recovery success therefore has the same provenance
as an ordinary one, including the parser's choice among derivations. -/
private theorem attempted {stops : List Nat} {n : Nat}
    (ok : Recovery.attempt c goal args syn src fuel n stops = some hit) :
    Completed syn fuel hit := by
  induction n generalizing stops with
  | zero => contradiction
  | succ n ih =>
    rw [Recovery.attempt] at ok
    simp only [Bind.bind,Option.bind] at ok
    split at ok
    · rename_i data found
      split at ok
      · rename_i chart built
        split at ok
        · cases ok
        · rename_i bucket read
          dsimp only at ok
          split at ok
          · rename_i d first
            refine ⟨data,d,?_,recovered ok⟩
            unfold verdict
            simp only [built,pure,Except.pure]
            split
            · rename_i bad
              rw [read] at bad
              contradiction
            · rename_i eq
              rw [read] at eq
              cases eq
              split <;> rename_i h <;> rw [first] at h <;> cases h
              rfl
          · split at ok
            · cases ok
            · exact ih ok
      · cases ok
    · cases ok

private theorem retried {tokens : Stream} {n i : Nat}
    (ok : Recovery.retry c goal args syn src fuel n tokens i = some hit) :
    Completed syn fuel hit := by
  unfold Recovery.retry at ok
  split at ok
  · rename_i e
    cases ok
    exact attempted e
  · dsimp only at ok
    split at ok
    · exact attempted ok
    · cases ok

private theorem repaired {tokens : Stream} {n i : Nat}
    (ok : Recovery.repair c goal args syn src fuel n tokens i = some hit) :
    Completed syn fuel hit := by
  unfold Recovery.repair at ok
  dsimp only at ok
  split at ok
  · split at ok
    · rename_i yes
      cases ok
      exact attempted yes
    · exact retried ok
  · exact retried ok

private theorem successful (ok : candidate syn fuel data = .ok (some hit)) :
    Completed syn fuel hit := by
  have yes : inspect syn fuel data = .ok (.yes hit) := by
    unfold candidate at ok
    split at ok <;> first | cases ok; assumption | cases ok
  unfold inspect at yes
  cases q : verdict c goal args data.tokens fuel with
  | error => simp [q,Bind.bind,Except.bind] at yes
  | ok answer =>
    cases answer with
    | yes d =>
      simp only [q,Bind.bind,Except.bind] at yes
      exact ⟨data,d,q,yes⟩
    | no =>
      simp only [q,Bind.bind,Except.bind,pure,Except.pure] at yes
      split at yes <;> try cases yes
      split at yes <;> try cases yes
      split at yes <;> try cases yes
      rename_i eq
      exact repaired eq

private theorem Completed.unique {other : Reading c goal args src}
    (left : Completed syn fuel hit) (right : Completed syn fuel other) : hit = other := by
  obtain ⟨a,p,chosen,x⟩ := left
  obtain ⟨b,q,selected,y⟩ := right
  obtain ⟨_,one⟩ := a.lexed
  obtain ⟨_,two⟩ := b.lexed
  have same := Slash.sameData a b (LexicalDeterminism.unique_tokens syn one two p q
    (completed_steps x) (completed_steps y)).2
  subst b
  rw [chosen] at selected
  cases selected
  rw [x] at y
  cases y
  rfl

/-- Even if a batch prediction succeeds before the previous recovery
algorithm, it must return exactly the same restored tree on success. -/
theorem repair_preserves {tokens : Stream} {n i : Nat}
    (old : Recovery.retry c goal args syn src fuel n tokens i = some hit) :
    Recovery.repair c goal args syn src fuel n tokens i = some hit := by
  unfold Recovery.repair
  dsimp only
  split
  · split
    · rename_i yes
      exact congrArg some ((attempted yes).unique (retried old))
    · exact old
  · exact old

private abbrev Certified (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :=
  {answer : Reading c goal args src // Completed syn fuel answer}

/-- Only the answer is retained at runtime. Its provenance identifies it
with the result of any successful candidate of the ordinary search. -/
private def regexp (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Option (Certified c goal args syn src fuel) := do
  if !Slash.repeated src then none
  let s ← Slash.scan c goal args syn fuel [] (goal == .Script || goal == .Module) [] src
  match q : verdict c goal args s.tokens fuel with
  | .ok (.yes d) =>
    match ok : complete syn fuel (Slash.certified s d) d with
    | .ok (.yes hit) => return ⟨hit,Slash.certified s d,d,q,ok⟩
    | _ => none
  | _ => none

/-- The original chart can fail before a template literal, for example
when the preceding function body requires semicolon insertion. Try
the same advancing recovery hints with the template goal checks deferred.
A failed hint cannot produce a negative result. -/
private def templates (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Nat → List Nat → Option (Certified c goal args syn src fuel)
  | 0, _ => none
  | n+1, stops => do
    let s ← Substitution.scan c goal args syn fuel stops 0 []
      (goal == .Script || goal == .Module) [] src
    match q : verdict c goal args s.tokens fuel with
    | .ok (.yes d) =>
      match ok : complete syn fuel (Substitution.certified s d) d with
      | .ok (.yes hit) => return ⟨hit,Substitution.certified s d,d,q,ok⟩
      | _ => none
    | .ok (.no _ chart) =>
      let reached := s.tokens.length - Recovery.remaining chart s.tokens.length
      let i ← Recovery.propose s.original stops reached
      templates c goal args syn src fuel n (i :: stops)
    | .error _ => none

private def trial (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Option (Certified c goal args syn src fuel) :=
  regexp c goal args syn src fuel <|>
    if Substitution.possible src then templates c goal args syn src fuel 9 [] else none

def ordinarySearch (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  searchContextualFast (lookup c fuel) (selectContext c goal args syn fuel) src
    (candidate syn fuel) .guided (rejectOracle syn (tests c goal args fuel))
    (Failure.gate (Failure.roleTests c goal args fuel))

theorem ordinary_rejected {syn : LexicalAudit.syntactic goal = true} {fuel : Nat}
    (miss : ordinarySearch c goal args syn src fuel = .ok none) :
    ParseFailure c goal args src := by
  apply ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,d,steps,_⟩⟩⟩
  obtain ⟨data,orig,mask,declined⟩ :=
    Failure.searched (find := lookup c fuel) (oracle := selectContext c goal args syn fuel)
      (tests := tests c goal args fuel) (syn := syn)
      (Failure.safe (Failure.roleTests c goal args fuel)) lex steps (Failure.full_paths syn d) 0 (candidate syn fuel) miss
  have aligned := data.aligned
  rw [orig,mask] at aligned
  have eq := aligned.unique (Augmented.of_steps steps)
  unfold candidate at declined
  split at declined
  · cases declined
  · rename_i no _
    rw [orig,mask,eq] at no
    exact no d steps
  · contradiction

/-- As before, the ordinary search fuses lexical rejection and
contextual scanning. This is the fallback on *every* missed guess. -/
def ordinary (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  if src.length ≥ 256 && containsLT src then
    Shared.run syn fuel (rejectOracle syn (tests c goal args fuel))
      (Failure.gate (Failure.roleTests c goal args fuel)) src (candidate syn fuel)
  else ordinarySearch c goal args syn src fuel

theorem ordinary_eq (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    ordinary c goal args syn src fuel =
    if src.length ≥ 256 && containsLT src then
      match LexicalFailure.reject c goal args src fuel with
      | some _ => .ok none
      | none => ordinarySearch c goal args syn src fuel
    else ordinarySearch c goal args syn src fuel := by
  unfold ordinary
  rw [Shared.run_eq]
  split
  · cases LexicalFailure.reject c goal args src fuel <;> rfl
  · rfl

def search (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  match trial c goal args syn src fuel with
  | some hit => .ok (some hit.val)
  | none => ordinarySearch c goal args syn src fuel

theorem search_rejected (miss : search c goal args syn src fuel = .ok none) :
    ParseFailure c goal args src := by
  unfold search at miss
  split at miss
  · cases miss
  · exact ordinary_rejected miss

/-- If a tentative regexp scan fails for any reason, including exhaustion
or a rejected ASI or supplemental check, run the original search unchanged. -/
def read (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Except CheckFailure (Option (Reading c goal args src)) :=
  match trial c goal args syn src fuel with
  | some hit => .ok (some hit.val)
  | none => ordinary c goal args syn src fuel

/-- Exact agreement with running the separate lexical-rejection pass
first, including fuel exhaustion and the choice of successful tree. -/
theorem read_eq (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    read c goal args syn src fuel =
    if src.length ≥ 256 && containsLT src then
      match LexicalFailure.reject c goal args src fuel with
      | some _ => .ok none
      | none => search c goal args syn src fuel
    else search c goal args syn src fuel := by
  unfold read search
  cases trial c goal args syn src fuel with
  | none => exact ordinary_eq ..
  | some fast =>
    simp only
    split
    · cases LexicalFailure.reject c goal args src fuel with
      | some no => exact (fast.val.property.derivation.excludes_failure no.down).elim
      | none => rfl
    · rfl

/-- Every conclusive answer is preserved, including the exact restored
tree for positives. Only inconclusive answers (for example, exhausted
prefix probes) can change, and only to a certified positive result. -/
theorem preserves {answer : Option (Reading c goal args src)}
    (ok : ordinary c goal args syn src fuel = .ok answer) :
    read c goal args syn src fuel = .ok answer := by
  unfold read
  cases trial c goal args syn src fuel with
  | none => exact ok
  | some fast =>
    simp only
    have found : ordinarySearch c goal args syn src fuel = .ok answer := by
      rw [ordinary_eq] at ok
      split at ok
      · split at ok
        · rename_i no _
          exact (fast.val.property.derivation.excludes_failure no.down).elim
        · exact ok
      · exact ok
    cases answer with
    | none =>
      exact (fast.val.property.derivation.excludes_failure (ordinary_rejected found)).elim
    | some hit =>
      obtain ⟨data,eq⟩ := Slash.scanned (lookup c fuel) (selectContext c goal args syn fuel)
        (rejectOracle syn (tests c goal args fuel)) .guided
        (Failure.gate (Failure.roleTests c goal args fuel)) 0 []
        (goal == .Script || goal == .Module) [] src (candidate syn fuel) found
      rw [fast.property.unique (successful eq)]

theorem rejected {syn : LexicalAudit.syntactic goal = true} {fuel : Nat}
    (miss : read c goal args syn src fuel = .ok none) :
    ParseFailure c goal args src := by
  rw [read_eq] at miss
  split at miss
  · split at miss
    · rename_i no _
      exact no.down
    · exact search_rejected miss
  · exact search_rejected miss

end Ecma262.Grammar.Chart.Combined

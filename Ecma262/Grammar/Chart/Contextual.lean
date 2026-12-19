module

public import Ecma262.Grammar.Chart.Contextual.Types

@[expose] public section

namespace Ecma262.Grammar.Chart
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {ε α : Type}
  {before : Stream} {first : Bool} {pending src : Source}

namespace ContextSearch

/-- Try the requested choices lazily. A certificate on any branch is
usable. Without one, retain the first error if even one attempt was
inconclusive, instead of silently treating it as a definite rejection. -/
def tryChoices (attempt : Bool → Except ε (Option α)) : List Bool → Except ε (Option α)
  | [] => .ok none
  | b :: bs =>
    match attempt b with
    | .ok (some a) => .ok (some a)
    | .ok none => tryChoices attempt bs
    | .error e =>
      match tryChoices attempt bs with
      | .ok (some a) => .ok (some a)
      | _ => .error e

theorem tryChoices_none (attempt : Bool → Except ε (Option α)) (bs : List Bool) :
    tryChoices attempt bs = .ok none ↔ ∀ b ∈ bs, attempt b = .ok none := by
  induction bs with
  | nil => simp [tryChoices]
  | cons b bs ih =>
    rw [tryChoices,List.forall_mem_cons]
    cases a : attempt b with
    | error e =>
      cases tryChoices attempt bs with
      | error => simp
      | ok x => cases x <;> simp
    | ok x => cases x <;> simp [ih]

theorem tryChoices_some (attempt : Bool → Except ε (Option α)) (bs : List Bool)
    (ok : tryChoices attempt bs = .ok (some x)) :
    ∃ b ∈ bs, attempt b = .ok (some x) := by
  induction bs with
  | nil => simp [tryChoices] at ok
  | cons b bs ih =>
    rw [tryChoices] at ok
    cases a : attempt b with
    | error e =>
      cases eq : tryChoices attempt bs with
      | error => simp [a,eq] at ok
      | ok ans =>
        cases ans with
        | none => simp [a,eq] at ok
        | some y =>
          simp only [a,eq,Except.ok.injEq,Option.some.injEq] at ok
          subst y
          obtain ⟨j,m,hit⟩ := ih eq
          exact ⟨j,.tail _ m,hit⟩
    | ok opt =>
      rw [a] at ok
      cases opt with
      | some => exact ⟨b,.head _,a.trans ok⟩
      | none =>
        obtain ⟨j,m,hit⟩ := ih ok
        exact ⟨j,.tail _ m,hit⟩

abbrev ContextAt (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) :=
  { p : Bool × Bool // lexicalContext c goal args before first p.1 p.2 }

/-- A successful non-trivia scan in the original context. Even on the
insertion path this evidence is required to justify the lookahead. -/
structure Look (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (src : Source) where
  ctx : ContextAt c goal args before first
  chunk : Source
  rest : Source
  step : Longest c (chooseGoal first ctx.val.1 ctx.val.2) src chunk rest
  keep : ¬ trivia c src rest

def Look.token (a : Look c goal args before first src) (pending : Source) : Token :=
  ⟨a.chunk,containsLT pending,pending⟩

structure Next (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) (inserted : Bool) where
  read : Look c goal args (whenInserted inserted before) first src
  probe : inserted = true → lookaheadAtInsertion c goal args before first pending src read.chunk

theorem Look.probe {chunk : Source} (a : Look c goal args before first src)
    (same : a.chunk = chunk ∨ ∀ suffix, ¬ allowed c goal args before (a.token pending) suffix) :
    lookaheadAtInsertion c goal args before first pending src chunk :=
  ⟨_,_,a.chunk,a.rest,a.ctx.property,a.step,a.keep,same⟩

/-- If lexical goals agree, reuse the first longest-match certificate.
Otherwise the new goal can consume a different amount of the source.
Only the latter result is emitted. The old token remains the basis of
the required rejection proof if its spelling changed. -/
def rescan (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (reject : RejectOracle c goal args ε) (pending : Source)
    (old : Look c goal args before first src) :
    Except ε (Option (Next c goal args before first pending src true)) := do
  let ctx ← oracle (whenInserted true before) first
  if eq : chooseGoal first old.ctx.val.1 old.ctx.val.2 = chooseGoal first ctx.val.1 ctx.val.2 then
    have step : Longest c (chooseGoal first ctx.val.1 ctx.val.2) src old.chunk old.rest := eq ▸ old.step
    return some ⟨⟨ctx,old.chunk,old.rest,step,old.keep⟩,fun _ => old.probe (.inl rfl)⟩
  else
    match ← longest lookup (chooseGoal first ctx.val.1 ctx.val.2) src with
    | .none _ | .found _ _ _ (.isTrue _) => return none
    | .found chunk rest step (.isFalse keep) =>
      if same : old.chunk = chunk then
        return some ⟨⟨ctx,chunk,rest,step,keep⟩,fun _ => old.probe (.inl same)⟩
      else
        let some no ← reject before (old.token pending) | return none
        return some ⟨⟨ctx,chunk,rest,step,keep⟩,fun _ => old.probe (.inr no.down)⟩

def choose (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (reject : RejectOracle c goal args ε) (pending : Source)
    (old : Look c goal args before first src) (ins : Bool) :
    Except ε (Option (Next c goal args before first pending src ins)) :=
  match ins with
  | false => .ok (some ⟨old,by intro eq; contradiction⟩)
  | true => rescan lookup oracle reject pending old

theorem progress (step : Longest c g src chunk rest) : rest.length < src.length := by
  rw [step.parts,List.length_append]
  have pos : 0 < chunk.length := List.length_pos_iff.mpr step.nonempty
  omega

/-- Scanning trivia keeps the augmented prefix unchanged. Cache its
context as long as the first-element flag has not changed. -/
def reuse (ctx : ContextAt c goal args before first) :
    Option (ContextAt c goal args before false) :=
  match first with
  | true => none
  | false => some ctx

/-- The continuation receives a candidate only at EOF. On rejection the
nearest untried choice is resumed, with its own pending trivia and goal.
Both recursion paths consume a nonempty longest lexical element. -/
def scanFromSource (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (reject : RejectOracle c goal args ε) (strategy : InsertionStrategy)
    (index : Nat) (before : Stream) (first : Bool) (pending src : Source)
    (cache : Option (ContextAt c goal args before first))
    (accept : ContextualFrom c goal args before first pending src → Except ε (Option α)) :
    Except ε (Option α) :=
  match src with
  | [] => tryChoices (fun b => accept (.eof b)) (strategy index before none)
  | head :: tail => do
    let ctx ← match cache with
      | some ctx => pure ctx
      | none => oracle before first
    match ← longest lookup (chooseGoal first ctx.val.1 ctx.val.2) (head :: tail) with
    | .none _ => return none
    | .found chunk rest step (.isTrue skip) =>
      scanFromSource lookup oracle reject strategy index before false (pending ++ chunk)
        rest (reuse ctx) (fun result => accept (.discard ctx.property step skip result))
    | .found chunk rest step (.isFalse keep) =>
      let old : Look c goal args before first (head :: tail) := ⟨ctx,chunk,rest,step,keep⟩
      let bits := strategy index before (some (old.token pending))
      tryChoices (fun ins => do
        let some chosen ← choose lookup oracle reject pending old ins | return none
        let t := chosen.read.token pending
        scanFromSource lookup oracle reject strategy (index + 1)
          (before ++ emitTokens ins t) false [] chosen.read.rest none
          (fun result => accept (.emit ins chosen.read.ctx.property chosen.probe
            chosen.read.step chosen.read.keep result))) bits
termination_by src.length
decreasing_by
  · exact progress step
  · exact progress chosen.read.step

end ContextSearch

/-- No certificate of a changed-token rejection is assumed by default. -/
def noRejections : RejectOracle c goal args ε := fun _ _ => .ok none

/-- A successful candidate is lexically certified. Its syntactic parse,
ASI.Steps, and refinements still have to be checked by the consumer.
Returning none from accept asks for the next permitted choice. -/
def searchContextual (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (src : Source) (accept : Contextual c goal args src → Except ε (Option α))
    (strategy : InsertionStrategy := .copyFirst) (reject : RejectOracle c goal args ε := noRejections) :
    Except ε (Option α) :=
  ContextSearch.scanFromSource lookup oracle reject strategy 0 [] (goal == .Script || goal == .Module)
    [] src none accept

def lexContextual (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (src : Source) (decisions : List Bool) (reject : RejectOracle c goal args ε := noRejections) :
    Except ε (Option (Contextual c goal args src)) :=
  searchContextual lookup oracle src (fun result => .ok (some result))
    (.decisions decisions) reject

end Ecma262.Grammar.Chart

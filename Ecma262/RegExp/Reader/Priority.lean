module

public import Ecma262.Grammar.Chart.Prefix
public import Ecma262.RegExp.Static

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

deriving instance DecidableEq for Grammar.Condition
deriving instance DecidableEq for Grammar.Rule

inductive Failure where
  | chart (why : Chart.CheckFailure)
  | missingCandidate
  | earlierAlternative
  | countMismatch
  | uncertifiedEarlyError
  | malformedLiteral
  | stringLimit
  deriving Repr

variable {c : Config} {env : Env} {src rest : Stream} {body : List Atom}

/-- A matching competitor need not have the selected endpoint. Span
conditions are checked on its own consumed prefix. -/
def competes (find : Chart.Lookup c Chart.CheckFailure) (env : Env) (src : Stream) (r : Rule) :
    Except Failure (Decidable (matchesRule c (productions c) env src r)) := do
  match Chart.Prefix.enabled env r with
  | .isFalse no => return .isFalse (fun yes => no yes.1)
  | .isTrue enabled =>
    let ends ← (Chart.deriveAll find env r.rhs src).mapError Failure.chart
    let hit := fun rest : Stream => r.check.holds c (spelling (src.take (src.length-rest.length)))
    if found : ends.val.any hit then
      return .isTrue (by
        obtain ⟨rest,mem,yes⟩ := List.any_eq_true.mp found
        have valid := (ends.property _).mp mem
        obtain ⟨part,eq⟩ := Chart.Body.suffix ends mem
        refine ⟨enabled,part,rest,eq,?_,valid⟩
        simpa [hit,eq] using yes)
    else
      return .isFalse (by
        rintro ⟨_,part,suffix,eq,checked,d⟩
        apply found
        exact List.any_eq_true.mpr ⟨suffix,(ends.property _).mpr d,by simp [hit,eq,checked]⟩)

abbrev First (c : Config) (env : Env) (src : Stream) (r : Rule) (rs : List Rule) : Prop :=
  ∃ before after, rs = before ++ r :: after ∧
    ∀ prior ∈ before, ¬ matchesRule c (productions c) env src prior

def first (find : Chart.Lookup c Chart.CheckFailure) (env : Env) (src : Stream) (r : Rule) :
    (rs : List Rule) → Except Failure (PLift (First c env src r rs))
  | [] => .error .missingCandidate
  | p :: ps => do
    if eq : p = r then return ⟨⟨[],ps,by rw [eq];rfl,by simp⟩⟩
    match ← competes find env src p with
    | .isTrue _ => throw .earlierAlternative
    | .isFalse no =>
      let found ← first find env src r ps
      return ⟨by
        obtain ⟨before,after,eq,prior⟩ := found.down
        refine ⟨p::before,after,by rw [eq];rfl,?_⟩
        intro earlier mem
        rcases List.mem_cons.mp mem with rfl|earlier
        · exact no
        · exact prior _ earlier⟩

def priority (find : Chart.Lookup c Chart.CheckFailure) (env : Env) (nt : NT)
    (src : Stream) (r : Rule) :
    Except Failure (PLift (firstMatch c (productions c) env nt src r)) := do
  if specific : orderedChoice c nt then
    let ok ← first find env src r (productions c nt)
    return ⟨fun _ => ok.down⟩
  else
    return ⟨fun h => False.elim (specific h)⟩

/-- This is a sufficient certificate for recursively ordered matching.
If an unrestricted earlier alternative also parses, decline this
certificate. Never infer a grammar rejection from such a collision. -/
def certify (find : Chart.Lookup c Chart.CheckFailure)
    {env : Env} {body : List Atom} {src rest : Stream}
    (d : Chart.D c env body src rest) : Except Failure (PLift (ordered d)) :=
  match d with
  | .done => .ok ⟨trivial⟩
  | .chars _ next | .word _ next | .char _ next | .noLT _ next | .look _ next
  | .skip next | .take next => certify find next
  | .call (r := r) (nt := nt) (ρ := ρ) (args := args) (part := part) (ts := tail)
      _ _ sub _ next => do
    let ok ← priority find (bindArgs c ρ args) nt (part ++ tail) r
    let inner ← certify find sub
    let later ← certify find next
    return ⟨⟨ok.down,inner.down,later.down⟩⟩
  | .token sub next => do
    let inner ← certify find sub
    let later ← certify find next
    return ⟨⟨inner.down,later.down⟩⟩

end Ecma262.RegExp.Reader

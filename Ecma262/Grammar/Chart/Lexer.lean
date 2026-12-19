module

public import Ecma262.Grammar.Chart.Lexer.Longest

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

abbrev Contexts := List (Bool × Bool)

variable {c : Config} {ε : Type} {g : Goal} {first r t : Bool}
  {pending src chunk rest : Source} {gs : Contexts}

def Lexeme.split? : Lexeme c g src → Option (Source × Source)
  | .none _ => Option.none
  | .found element remaining _ _ => some (element,remaining)

theorem Lexeme.split_iff (answer : Lexeme c g src) (chunk rest : Source) :
    answer.split? = some (chunk,rest) ↔ Longest c g src chunk rest := by
  cases answer with
  | none no => simp [split?,no]
  | found element remaining step skip =>
    simp only [split?,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun ⟨e,f⟩ => e ▸ f ▸ step,fun other => step.unique other⟩

/-- The syntactic goal choices are supplied externally, one for each
input element including trivia. Rejecting one such list is not a
statement about different goal choices or about ASI. -/
inductive Scanned (c : Config) (first : Bool) (pending : Source)
    (gs : Contexts) (src : Source) where
  | invalid (no : ∀ ts, ¬ Scan c first pending gs src ts)
  | valid (ts : Stream) (scan : Scan c first pending gs src ts)

def Scanned.tokens? : Scanned c first pending gs src → Option Stream
  | .invalid _ => none
  | .valid ts _ => some ts

theorem Scanned.tokens_iff (answer : Scanned c first pending gs src) (ts : Stream) :
    answer.tokens? = some ts ↔ Scan c first pending gs src ts := by
  cases answer with
  | invalid no => simp [tokens?,no]
  | valid xs checked =>
    simp only [tokens?,Option.some.injEq]
    exact ⟨fun eq => eq ▸ checked,fun other => checked.deterministic other⟩

private def prependTrivia (step : Longest c (chooseGoal first r t) src chunk rest)
    (skip : trivia c src rest)
    (after : Scanned c false (pending ++ chunk) gs rest) :
    Scanned c first pending ((r,t) :: gs) src :=
  match after with
  | .valid ts valid => .valid ts (.discard step skip valid)
  | .invalid no => .invalid (by
      intro ts all
      cases all with
      | discard other _ tail =>
        obtain ⟨rfl,rfl⟩ := step.unique other
        exact no _ tail
      | emit other keep _ =>
        obtain ⟨_,rfl⟩ := step.unique other
        exact keep skip)

private def prependToken (pending : Source) (step : Longest c (chooseGoal first r t) src chunk rest)
    (keep : ¬ trivia c src rest) (after : Scanned c false [] gs rest) :
    Scanned c first pending ((r,t) :: gs) src :=
  match after with
  | .valid ts valid =>
    .valid (⟨chunk,containsLT pending,pending⟩ :: ts) (.emit step keep valid)
  | .invalid no => .invalid (by
      intro ts all
      cases all with
      | discard other skip _ =>
        obtain ⟨_,rfl⟩ := step.unique other
        exact keep skip
      | emit other _ tail =>
        obtain ⟨_,rfl⟩ := step.unique other
        exact no _ tail)

/-- Each recursive call consumes one supplied lexical context. The
Longest proof independently ensures strict progress in the source. -/
def scanFrom (lookup : Lookup c ε) (first : Bool) (pending : Source) :
    (gs : Contexts) → (src : Source) → Except ε (Scanned c first pending gs src)
  | [], [] => .ok (.valid [] .endOfInput)
  | [], _ :: _ => .ok (.invalid (by intro _ p; cases p))
  | (r,t) :: gs, src => do
    match ← longest lookup (chooseGoal first r t) src with
    | .none no => return .invalid (by
        intro ts p
        cases p with
        | discard step _ _ | emit step _ _ => exact no _ _ step)
    | .found chunk rest step (.isTrue skip) =>
      return prependTrivia step skip (← scanFrom lookup false (pending ++ chunk) gs rest)
    | .found _ rest step (.isFalse keep) =>
      return prependToken pending step keep (← scanFrom lookup false [] gs rest)

def scan (lookup : Lookup c ε) (contexts : Contexts) (src : Source) :
    Except ε (Scanned c true [] contexts src) :=
  scanFrom lookup true [] contexts src

/-- Projection for consumers needing just the token stream. The outer
error reports an uncertified chart query. The inner none reports a
proved failure of Scan with exactly the supplied goal choices. -/
def tokenize (lookup : Lookup c ε) (contexts : Contexts) (src : Source) :
    Except ε (Option Stream) :=
  match scan lookup contexts src with
  | .error e => .error e
  | .ok answer => .ok answer.tokens?

theorem scan_iff (lookup : Lookup c ε) (contexts : Contexts) (src : Source)
    (checked : tokenize lookup contexts src = .ok tokens) (ts : Stream) :
    tokens = some ts ↔ tokenizes c contexts src ts := by
  unfold tokenize at checked
  split at checked
  · contradiction
  next answer _ =>
    cases checked
    exact answer.tokens_iff ts

theorem rejection_iff (lookup : Lookup c ε) (contexts : Contexts) (src : Source)
    (checked : tokenize lookup contexts src = .ok tokens) :
    tokens = none ↔ ∀ ts, ¬ tokenizes c contexts src ts := by
  simp only [← scan_iff lookup contexts src checked]
  cases tokens <;> simp

end Ecma262.Grammar.Chart

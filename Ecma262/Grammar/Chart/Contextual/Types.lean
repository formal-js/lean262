module

public import Ecma262.Grammar.Chart.Lexer
public import Ecma262.Grammar.ASI

@[expose] public section

namespace Ecma262.Grammar.Chart

open ASI

/-- The prefix already includes earlier virtual semicolons. The first
input element uses the initial goal only for Script and Module. -/
abbrev ContextOracle (c : Config) (goal : NT) (args : List Argument) (ε : Type) :=
  (before : Stream) → (first : Bool) →
    Except ε { p : Bool × Bool // lexicalContext c goal args before first p.1 p.2 }

/-- Only used if insertion changes the spelling. An unknown answer
does not certify rejection. A proof must exclude every continuation. -/
abbrev RejectOracle (c : Config) (goal : NT) (args : List Argument) (ε : Type) :=
  (before : Stream) → (old : Token) →
    Except ε (Option (PLift (∀ suffix, ¬ allowed c goal args before old suffix)))

/-- One decision for each non-trivia token, and optionally one for EOF.
Tokens in the prefix are already augmented. The lookahead uses the
lexical goal *before* insertion. None denotes the end of the source. -/
abbrev InsertionStrategy := Nat → Stream → Option Token → List Bool

namespace InsertionStrategy

def direct : InsertionStrategy := fun _ _ _ => [false]
def eofOnly : InsertionStrategy := fun _ _ tok => if tok.isNone then [false,true] else [false]
def unpruned : InsertionStrategy := fun _ _ _ => [false,true]

def feasible (before : Stream) (old : Token) : Bool :=
  old.lineBefore || old.text.head? == some 125 || afterRightParen before

def copyFirst : InsertionStrategy := fun _ before tok =>
  match tok with
  | none => [false,true]
  | some old => if feasible before old then [false,true] else [false]

/-- Malformed decision lists stop the branch. The optional final entry
defaults to false. Extra decisions and missing token decisions are errors
in the choice of path, not evidence of lexical rejection. -/
def decisions (bits : List Bool) : InsertionStrategy := fun i _ tok =>
  match tok with
  | some _ => bits[i]?.toList
  | none => if bits.length = i then [false]
            else if bits.length = i + 1 then bits[i]?.toList else []

/-- Every insertion justified by BeforeToken survives the pruning test.
Use the initial code point, since the old lexical context might recognize
a longer template token where the new context recognizes a right brace. -/
theorem feasible_of_site
    (oldStep : Longest c g₁ src old oldRest)
    (newStep : Longest c g₂ src chunk newRest)
    (site : BeforeToken c goal args before ⟨chunk,line,pending⟩ rest role) :
    feasible before ⟨old,line,pending⟩ = true := by
  have right : chunk = [125] → old.head? = some 125 := by
    intro eq
    have parts := oldStep.parts.symm.trans newStep.parts
    cases old with
    | nil => exact False.elim (oldStep.nonempty rfl)
    | cons p ps =>
      rw [eq] at parts
      exact congrArg List.head? parts
  simp only [feasible,Bool.or_eq_true,beq_iff_eq]
  cases site with
  | offending _ yes =>
    simp only [insertSemicolon,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
    rcases yes.2 with (l|b)|⟨p,_⟩
    · exact .inl (.inl l)
    · exact .inl (.inr (right b))
    · exact .inr p
  | restricted _ yes =>
    exact .inl (.inl (Bool.and_eq_true_iff.mp yes).2)

theorem copyFirst_keeps_site (i : Nat)
    (oldStep : Longest c g₁ src old oldRest)
    (newStep : Longest c g₂ src chunk newRest)
    (site : BeforeToken c goal args before ⟨chunk,line,pending⟩ rest role) :
    true ∈ copyFirst i before (some ⟨old,line,pending⟩) := by
  simp [copyFirst,feasible_of_site oldStep newStep site]

end InsertionStrategy

/-- The augmented stream has exactly the designated virtual semicolons,
including at most one at EOF. This concerns lexical candidates. ASI.Steps
additionally checks the syntactic grounds and the role of each insertion. -/
inductive Augmented : Stream → Stream → List Bool → Prop where
  | finish : Augmented [] [] []
  | eof : Augmented [] [semi] [true]
  | emit (inserted : Bool) (t : Token) (tail : Augmented original tokens marks) :
      Augmented (t :: original) (emitTokens inserted t ++ tokens) (emitMask inserted ++ marks)

theorem Augmented.restore (a : Augmented original tokens marks) :
    written marks tokens = original := by
  induction a with
  | finish | eof => rfl
  | emit ins t _ ih => cases ins <;> simp [written,emitMask,emitTokens,ih]

theorem Augmented.count (a : Augmented original tokens marks) :
    marks.length = tokens.length := by
  induction a with
  | finish | eof => rfl
  | emit ins t _ ih => cases ins <;> simp [emitMask,emitTokens,ih]

structure ContextualFrom (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) where
  contexts : Contexts
  original : Stream
  tokens : Stream
  marks : List Bool
  lexed : Lexed c goal args before first pending contexts src original marks
  aligned : Augmented original tokens marks

abbrev Contextual (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  ContextualFrom c goal args [] (goal == .Script || goal == .Module) [] src

namespace ContextualFrom

variable {c : Config} {goal : NT} {args : List Argument} {before : Stream} {first : Bool}
  {pending src : Source}

theorem restore (result : ContextualFrom c goal args before first pending src) :
    written result.marks result.tokens = result.original := result.aligned.restore

theorem count (result : ContextualFrom c goal args before first pending src) :
    result.marks.length = result.tokens.length := result.aligned.count

def eof (inserted : Bool) : ContextualFrom c goal args before first pending [] :=
  if inserted then ⟨[],[],[semi],[true],.eof (.inr rfl),.eof⟩
  else ⟨[],[],[],[],.eof (.inl rfl),.finish⟩

def discard (ctx : lexicalContext c goal args before first r template)
    (step : Longest c (chooseGoal first r template) src chunk rest)
    (skip : trivia c src rest)
    (after : ContextualFrom c goal args before false (pending ++ chunk) rest) :
    ContextualFrom c goal args before first pending src :=
  ⟨(r,template) :: after.contexts,after.original,after.tokens,after.marks,
    .discard ctx step skip after.lexed,after.aligned⟩

def emit (inserted : Bool)
    (ctx : lexicalContext c goal args (whenInserted inserted before) first r template)
    (probe : inserted = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r template) src chunk rest)
    (keep : ¬ trivia c src rest)
    (after : ContextualFrom c goal args
      (before ++ emitTokens inserted ⟨chunk,containsLT pending,pending⟩) false [] rest) :
    ContextualFrom c goal args before first pending src :=
  let token : Token := ⟨chunk,containsLT pending,pending⟩
  ⟨(r,template) :: after.contexts,token :: after.original,emitTokens inserted token ++ after.tokens,
    emitMask inserted ++ after.marks,.emit ctx probe step keep after.lexed,.emit inserted token after.aligned⟩

end ContextualFrom

end Ecma262.Grammar.Chart

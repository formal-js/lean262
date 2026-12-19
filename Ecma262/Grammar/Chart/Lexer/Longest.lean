module

public import Ecma262.Grammar.Chart.Lexer.Endpoints

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

variable {c : Config} {ε : Type}

/-- Look up an exact endpoint. The same source may yield many replies. -/
def lexicalAt (lookup : Lookup c ε) (nt : NT) (src rest : Source) :
    Except ε (Decidable (lexical c nt src rest)) := do
  let rows : LexicalRows c nt src ← lookup (lexicalQuery c nt src)
  return rows.matches rest

private def tryEither {P Q : Prop} (left : Except ε (Decidable P))
    (right : Unit → Except ε (Decidable Q)) : Except ε (Decidable (P ∨ Q)) := do
  match ← left with
  | .isTrue yes => return .isTrue (.inl yes)
  | .isFalse no =>
    match ← right () with
    | .isTrue yes => return .isTrue (.inr yes)
    | .isFalse no' => return .isFalse (fun hit => no' (hit.resolve_left no))

/-- The definition of trivia is independent of the chosen input-element
goal. For instance, identifying a comment requires matching the full
chosen span, not just a prefix beginning with a slash. -/
def isTrivia (lookup : Lookup c ε) (src rest : Source) :
    Except ε (Decidable (trivia c src rest)) :=
  tryEither (lexicalAt lookup .WhiteSpace src rest) fun _ =>
  tryEither (lexicalAt lookup .LineTerminator src rest) fun _ =>
  tryEither (lexicalAt lookup .Comment src rest) fun _ =>
  tryEither (lexicalAt lookup .HashbangComment src rest) fun _ =>
    lexicalAt lookup .HTMLCloseComment src rest

def NumberRestriction (c : Config) (src rest : Source) : Prop :=
  lexical c .NumericLiteral src rest →
    ∀ endPos, ¬lexical c .IdentifierStart rest endPos ∧ ¬lexical c .DecimalDigit rest endPos

/-- A negative answer at the token endpoint is sufficient to discharge
the numeric restriction. A positive one requires checking every possible
endpoint of IdentifierStart and DecimalDigit on the remaining source. -/
def afterNumber (lookup : Lookup c ε) (src rest : Source) :
    Except ε (Decidable (NumberRestriction c src rest)) := do
  match ← lexicalAt lookup .NumericLiteral src rest with
  | .isFalse notNumber => return .isTrue (fun yes => False.elim (notNumber yes))
  | .isTrue number =>
    let ids : LexicalRows c .IdentifierStart rest ← lookup (lexicalQuery c .IdentifierStart rest)
    match ids.absent with
    | .isFalse someId => return .isFalse (fun ok => someId (fun endPos => (ok number endPos).1))
    | .isTrue noId =>
      let digits : LexicalRows c .DecimalDigit rest ← lookup (lexicalQuery c .DecimalDigit rest)
      match digits.absent with
      | .isFalse someDigit =>
        return .isFalse (fun ok => someDigit (fun endPos => (ok number endPos).2))
      | .isTrue noDigit => return .isTrue (fun _ endPos => ⟨noId endPos,noDigit endPos⟩)

/-- A checked rejection rules out *all* candidate spans. A chart that
cannot certify one of the queried answer sets produces an exception
instead of either of these constructors. -/
inductive Lexeme (c : Config) (g : Goal) (src : Source) where
  | none (no : ∀ chunk rest, ¬ Longest c g src chunk rest)
  | found (chunk rest : Source) (step : Longest c g src chunk rest)
      (skip : Decidable (trivia c src rest))

def longest (lookup : Lookup c ε) (g : Goal) (src : Source) :
    Except ε (Lexeme c g src) := do
  let rows : LexicalRows c g.nt src ← lookup (lexicalQuery c g.nt src)
  if has : rows.val ≠ [] then
    let m := rows.maximum has
    if nonempty : m.chunk ≠ [] then
      match ← afterNumber lookup src m.rest with
      | .isTrue ok =>
        return .found m.chunk m.rest ⟨m.parts,nonempty,m.recognized,m.maximal,ok⟩
          (← isTrivia lookup src m.rest)
      | .isFalse blocked => return .none (by
          intro chunk rest step
          have eq := (m.unique step).2
          apply blocked
          rw [eq]
          exact step.afterNumber)
    else
      return .none (by
        intro chunk rest step
        have eq := (m.unique step).1
        exact nonempty (eq.symm ▸ step.nonempty))
  else
    return .none (by
      intro chunk rest step
      obtain ⟨a,mem,_⟩ := (rows.endpoint rest).mp step.recognized
      exact has (List.ne_nil_of_mem mem))

end Ecma262.Grammar.Chart

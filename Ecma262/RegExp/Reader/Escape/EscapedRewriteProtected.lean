module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteReplay

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- Each successful call in this table ends in the outside state.
An escaped entry starts after the reverse solidus has been consumed.
IdentityEscape in particular must have UnicodeMode enabled. -/
def entry : NT → Option (State × Bool)
  | .AtomEscape | .CharacterEscape | .IdentityEscape => some (.escaped,true)
  | .CharacterClassEscape | .DecimalEscape | .NonZeroDigit | .SyntaxCharacter
  | .ControlEscape | .RegExpUnicodeEscapeSequence | .HexEscapeSequence => some (.escaped,false)
  | .GroupSpecifier | .GroupName | .RegExpIdentifierName | .RegExpIdentifierStart
  | .RegExpIdentifierPart | .IdentifierStartChar | .IdentifierPartChar | .UnicodeIDStart
  | .UnicodeIDContinue | .UnicodeLeadSurrogate | .UnicodeTrailSurrogate | .Quantifier
  | .QuantifierPrefix | .DecimalDigits | .DecimalDigit | .NumericLiteralSeparator
  | .RegularExpressionModifiers | .RegularExpressionModifier | .AsciiLetter | .HexDigit
  | .HexDigits | .Hex4Digits | .HexLeadSurrogate | .HexTrailSurrogate | .HexNonSurrogate
  | .CodePoint | .UnicodePropertyValueExpression | .UnicodePropertyName
  | .UnicodePropertyNameCharacters | .UnicodePropertyNameCharacter | .UnicodePropertyValue
  | .UnicodePropertyValueCharacters | .UnicodePropertyValueCharacter
  | .LoneUnicodePropertyNameOrValue => some (.outside,false)
  | _ => none

def permitted (nt : NT) (mode : Bool) (s : State) :=
  (entry nt).any fun (start,required) => s == start && (!required || mode)

def route (mode : Bool) : State → List Atom → Bool
  | s,[] => s == .outside
  | s,.chars txt :: rest => good s txt && route mode (walk s txt) rest
  | s,.char cls :: rest => s == .outside && fixedAtom (.char cls) && route mode .outside rest
  | s,.call nt args :: rest =>
    permitted nt (bindArgs {} (fun _ => mode) args .UnicodeMode) s && route mode .outside rest
  | s,.look .. :: rest => route mode s rest
  | s,.opt (.call nt args) :: rest =>
    permitted nt (bindArgs {} (fun _ => mode) args .UnicodeMode) s &&
      route mode .outside rest && route mode s rest
  | _,_ => false

def routing (nt : NT) (u : Bool) (s : State) (r : Rule) : Bool :=
  !permitted nt u s || r.conditions.contains (.UnicodeMode,!u) || route u s r.rhs

variable {nt : NT} {s : State} {u : Bool} {r : Rule} {ts rest : Grammar.Stream}
    {c : Config} {ρ : Env} {body : List Atom}

private theorem routes (defined : entry nt ≠ none) (u : Bool) (s : State) :
    (productions {} nt).all (routing nt u s) = true := by
  unfold entry at defined
  split at defined <;> try contradiction
  all_goals cases s <;> cases u <;> rfl

private theorem called (main : (c.annexB && !c.unicodePattern) = false) (ready : permitted nt u s)
    (mem : r ∈ productions c nt) (on : ∀ v, (.UnicodeMode,v) ∈ r.conditions → u = v) :
    route u s r.rhs := by
  have defined : entry nt ≠ none := by intro no;rw [permitted,no] at ready;contradiction
  have known : role nt ≠ .unknown := by
    unfold entry at defined;split at defined <;> first | contradiction | decide
  rw [main_rules main known] at mem
  have guard : ¬(.UnicodeMode,!u) ∈ r.conditions := by
    intro h
    have bad := on _ h
    cases u <;> contradiction
  have test := List.all_eq_true.mp (routes defined u s) r mem
  simpa [routing,ready,guard] using test

private theorem propagate (args : List Argument) :
    bindArgs c ρ args .UnicodeMode = bindArgs {} (fun _ => ρ .UnicodeMode) args .UnicodeMode := by
  unfold bindArgs
  split <;> rfl

private theorem selected_char {cls : Grammar.Class} {p : CodePoint}
    (atom : fixedAtom (.char cls) = true) (read : cls.accepts p = true) :
    Valid .outside [p.val] .outside := by
  have none : p.val ∉ [47,10,13,8232,8233,91,92] := by
    intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h <;> cases cls <;>
      first | contradiction | (unfold Class.accepts at read;rw [h] at read; contradiction)
  simp at none
  simp [Valid,allowed,good,walk,advance,none]


theorem protected_body (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (permit : route (ρ .UnicodeMode) s body) :
    Valid s (spelling (d.forest.flatMap Node.span)) .outside := by
  induction d generalizing s with
  | done =>
    have eq : s = .outside := eq_of_beq permit
    subst s;exact ⟨rfl,rfl⟩
  | chars h _ ih =>
    rw [route,Bool.and_eq_true] at permit
    rw [Derivation.forest,List.flatMap_cons,Node.span,
      show ∀ a b, spelling (a ++ b) = spelling a ++ spelling b from fun _ _ => List.flatMap_append,
      Notation.spelling_input,h]
    exact Valid.append ⟨permit.1,rfl⟩ (ih permit.2)
  | char h _ ih =>
    rw [route,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at permit
    obtain ⟨⟨rfl,head⟩,tail⟩ := permit
    exact Valid.append (selected_char head h) (ih tail)
  | look _ _ ih => exact ih permit
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    rw [route,Bool.and_eq_true] at permit
    exact ih permit.2
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    rw [route,Bool.and_eq_true] at permit
    exact ih permit.1
  | @call nt rule env args part _ _ _ mem on sub _ _ left right =>
    rw [route,Bool.and_eq_true,← propagate (c := c)] at permit
    have inside := left (called main permit.1 mem (on _))
    rw [List.append_cancel_right sub.forest_span] at inside
    rw [Derivation.forest,List.flatMap_cons,Node.span,
      show ∀ a b, spelling (a ++ b) = spelling a ++ spelling b from fun _ _ => List.flatMap_append]
    exact Valid.append inside (right permit.2)
  | _ => contradiction

end Ecma262.RegExp.Reader.EscapedRewrite

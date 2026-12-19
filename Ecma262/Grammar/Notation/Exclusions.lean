module

public import Ecma262.Grammar.Notation.Lookahead

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation
variable {c : Config} {ρ : Env} {nt : NT} {words : List (List Nat)}
  {part rest : Stream} {src left tail : Source}

/-- A list of literal spellings denotes exactly a complete lexical language. -/
def Denotes (c : Config) (nt : NT) (words : List (List Nat)) :=
  ∀ ps : Source, ps.map Fin.val ∈ words ↔ lexical c nt ps []

theorem denotes_rows (h : productions c nt = rows .chars words) : Denotes c nt words := by
  intro ps
  simpa [lexical] using
    (finite_text (ρ := fun _ => false) (left := ps) (tail := []) h).symm

def lines : List (List Nat) := [[10],[13],[8232],[8233]]
def escapes : List (List Nat) := SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]]

private theorem escape_text :
    Derives c ρ [.call .EscapeCharacter []] (input (left ++ tail)) (input tail) ↔
      left.map Fin.val ∈ escapes := by
  have singles : productions c .SingleEscapeCharacter = rows .chars SingleEscapeCharacter := rfl
  have digits : productions c .DecimalDigit = rows .chars DecimalDigit := rfl
  have eq : input (left ++ tail) = input left ++ input tail := List.map_append
  rw [eq,row_iff,←eq]
  change (∃ r ∈ rulesEscapeCharacter, _) ↔ _
  simp only [rulesEscapeCharacter,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left,enabled,List.all_nil,Condition.holds,true_and,and_true,
    finite_text singles,finite_text digits,chars_part,escapes,List.mem_append,or_assoc]

theorem escape_language (c : Config) : Denotes c .EscapeCharacter escapes := by
  intro ps
  simpa [lexical] using
    (escape_text (c := c) (ρ := fun _ => false) (left := ps) (tail := [])).symm

/-- But not examines the entire expansion, independently of any prefix
another symbol could consume or of the remaining input. -/
theorem exclude_iff (lang : Denotes c nt words) (part : Stream) :
    (Condition.exclude words).holds c (spelling part) = true ↔
      ¬lexical c nt (part.flatMap Token.text) [] := by
  have eq : spelling part = (part.flatMap Token.text).map Fin.val := by
    simp [spelling,List.map_flatMap]
  rw [eq,←lang]
  simp [Condition.holds]

theorem named_exclusions (c : Config) :
    Denotes c .ReservedWord ReservedWord ∧ Denotes c .LineTerminator lines ∧
    Denotes c .EscapeCharacter escapes ∧ Denotes c .SyntaxCharacter SyntaxCharacter ∧
    Denotes c .ClassSetSyntaxCharacter ClassSetSyntaxCharacter :=
  ⟨denotes_rows rfl,denotes_rows rfl,escape_language c,denotes_rows rfl,denotes_rows rfl⟩

theorem exclude_union (left right : List (List Nat)) (text : List Nat) :
    (Condition.exclude (left ++ right)).holds c text = true ↔
      (Condition.exclude left).holds c text = true ∧
      (Condition.exclude right).holds c text = true := by
  simp [Condition.holds]

/-- The actual syntactic Identifier production uses the lexical
IdentifierName and ReservedWord languages on the same token. -/
theorem identifier_iff (t : Token) :
    Derives c ρ [.call .Identifier []] (t :: rest) rest ↔
      lexical c .IdentifierName t.text [] ∧ ¬lexical c .ReservedWord t.text [] := by
  have row : productions c .Identifier =
      [⟨[],[.token .IdentifierName []],.exclude ReservedWord⟩] := rfl
  rw [show t :: rest = [t] ++ rest from rfl,single_row row,token_iff,
    exclude_iff (named_exclusions c).1]
  simp [lexical,input]

theorem non_escape_iff :
    lexical c .NonEscapeCharacter (left ++ tail) tail ↔
      lexical c .SourceCharacter (left ++ tail) tail ∧
      ¬lexical c .EscapeCharacter left [] ∧ ¬lexical c .LineTerminator left [] := by
  have row : productions c .NonEscapeCharacter =
      [⟨[],[.call .SourceCharacter []],.exclude (escapes ++ lines)⟩] := rfl
  unfold lexical
  rw [show input (left ++ tail) = input left ++ input tail from List.map_append,single_row row,
    exclude_union,exclude_iff (escape_language c),exclude_iff (named_exclusions c).2.1]
  simp [input,List.flatMap_map,lexical]

/-- UnicodeIDContinue is not a list of literal exclusions. On the
one-character input admitted by the positive side of the rule the
nonContinue test coincides with language subtraction. -/
theorem non_continue_iff (source : lexical c .SourceCharacter (left ++ tail) tail) :
    Condition.nonContinue.holds c (spelling (input left)) = true ↔
      ¬lexical c .UnicodeIDContinue left [] := by
  obtain ⟨p,rfl,_⟩ := (descriptive_phrase .source).mp source
  have cont := descriptive_phrase (c := c) (ρ := fun _ => false)
    (left := [p]) (tail := []) .continuation
  simpa [lexical,spelling_input,Condition.holds,Phrase.describes,Phrase.name] using not_congr cont.symm

theorem identity_escape (base : (c.annexB && !c.unicodePattern) = false) :
    lexical c .IdentityEscape (left ++ tail) tail ↔
      lexical c .SourceCharacter (left ++ tail) tail ∧ ¬lexical c .UnicodeIDContinue left [] := by
  have rules : productions c .IdentityEscape = rulesIdentityEscape := by
    change (if c.annexB && !c.unicodePattern then rulesIdentityEscape_B else rulesIdentityEscape) = _
    rw [base];rfl
  have eq : input (left ++ tail) = input left ++ input tail := List.map_append
  unfold lexical
  rw [eq,row_iff,rules,←eq]
  simp only [rulesIdentityEscape,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left]
  have guard (body : List Atom) (chk : Condition) (b : Bool) :
      enabled (suffix (fun _ => false) []) ⟨[(.UnicodeMode,b)],body,chk⟩ = !b := by cases b <;> rfl
  simp only [guard,Bool.not_true,Bool.not_false,Bool.false_eq_true,false_and,false_or,true_and]
  exact and_congr_right fun source => non_continue_iff source

end Ecma262.Grammar.Notation

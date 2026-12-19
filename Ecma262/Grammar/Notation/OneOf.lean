module

public import Ecma262.Grammar.Notation.Terminals

@[expose] public section

namespace Ecma262.Grammar.Notation

variable {c : Config} {ρ : Env} {nt : NT} {words : List (List Nat)}
  {ts rest : Stream} {src left tail : Source}

def ascii (s : String) : List Nat := s.toList.map Char.toNat
def letters (s : String) : List (List Nat) := (ascii s).map (fun x => [x])
def literals (ss : List String) : List (List Nat) := ss.map ascii

/-- The fixed-width alternatives in all 24 one-of definitions, grouped
by their alphabets. A syntactic operator is always a whole token. -/
inductive OneOf : NT → (List Nat → Atom) → List (List Nat) → Prop
  | asciiLetter : OneOf .AsciiLetter .chars
      (letters "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")
  | reserved : OneOf .ReservedWord .chars (literals
      ["await","break","case","catch","class","const","continue","debugger","default",
       "delete","do","else","enum","export","extends","false","finally","for","function",
       "if","import","in","instanceof","new","null","return","super","switch","this",
       "throw","true","try","typeof","var","void","while","with","yield"])
  | punctuator : OneOf .OtherPunctuator .chars (literals
      ["{","(",")","[","]",".","...",";",",","<",">","<=",">=","==","!=","===","!==",
       "+","-","*","%","**","++","--","<<",">>",">>>","&","|","^","!","~","&&","||",
       "??","?",":","=","+=","-=","*=","%=","**=","<<=",">>=",">>>=","&=","|=","^=",
       "&&=","||=","??=","=>"])
  | decimal : OneOf .DecimalDigit .chars (letters "0123456789")
  | nonZero : OneOf .NonZeroDigit .chars (letters "123456789")
  | exponent : OneOf .ExponentIndicator .chars (letters "eE")
  | binary : OneOf .BinaryDigit .chars (letters "01")
  | octal : OneOf .OctalDigit .chars (letters "01234567")
  | nonOctal : OneOf .NonOctalDigit .chars (letters "89")
  | hex : OneOf .HexDigit .chars (letters "0123456789abcdefABCDEF")
  | singleEscape : OneOf .SingleEscapeCharacter .chars (letters "'\"\\bfnrtv")
  | zeroToThree : OneOf .ZeroToThree .chars (letters "0123")
  | fourToSeven : OneOf .FourToSeven .chars (letters "4567")
  | nonOctalEscape : OneOf .NonOctalDecimalEscapeSequence .chars (letters "89")
  | multiplicative : OneOf .MultiplicativeOperator .word (letters "*/%")
  | assignment : OneOf .AssignmentOperator .word (literals
      ["*=","/=","%=","+=","-=","<<=",">>=",">>>=","&=","^=","|=","**="])
  | sign : OneOf .ASCIISign .chars (letters "+-")
  | separator : OneOf .TemporalDecimalSeparator .chars (letters ".,")
  | modifier : OneOf .RegularExpressionModifier .chars (letters "ims")
  | syntaxChar : OneOf .SyntaxCharacter .chars (letters "^$\\.*+?()[]{}|")
  | control : OneOf .ControlEscape .chars (letters "fnrtv")
  | reservedDouble : OneOf .ClassSetReservedDoublePunctuator .chars (literals
      ["&&","!!","##","$$","%%","**","++",",,","..","::",";;","<<","==",">>","??",
       "@@","^^","``","~~"])
  | classSyntax : OneOf .ClassSetSyntaxCharacter .chars (letters "()[]{}/-\\|")
  | classReserved : OneOf .ClassSetReservedPunctuator .chars (letters "&-!#%,:;<=>@`~")

def rows (sym : List Nat → Atom) (ws : List (List Nat)) : List Rule :=
  ws.map fun text => ⟨[],[sym text],.always⟩

set_option maxRecDepth 4096 in
theorem one_of_rules (c : Config) (h : OneOf nt sym words) :
    productions c nt = rows sym words := by cases h <;> rfl

theorem rows_iff (h : productions c nt = rows sym words) :
    Derives c ρ [.call nt []] ts rest ↔
      ∃ text ∈ words, Derives c (fun _ => false) [sym text] ts rest := by
  rw [alternative_iff,h]
  constructor
  · rintro ⟨_,_,mem,_,_,sub,_⟩
    obtain ⟨text,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨text,h,sub⟩
  · rintro ⟨text,mem,⟨d⟩⟩
    obtain ⟨part,eq⟩ := d.suffix
    exact ⟨_,part,List.mem_map.mpr ⟨text,mem,rfl⟩,eq,rfl,⟨d⟩,rfl⟩

theorem one_of_iff (h : OneOf nt sym words) :
    Derives c ρ [.call nt []] ts rest ↔
      ∃ text ∈ words, Derives c (fun _ => false) [sym text] ts rest :=
  rows_iff (one_of_rules c h)

theorem finite_text (h : productions c nt = rows .chars words) :
    Derives c ρ [.call nt []] (input (left ++ tail)) (input tail) ↔
      left.map Fin.val ∈ words := by
  rw [rows_iff h]
  simp only [chars_part,exists_eq_right']

theorem finite_token (h : OneOf nt .word words) (t : Token) :
    Derives c ρ [.call nt []] (t :: rest) rest ↔ t.text.map Fin.val ∈ words := by
  rw [one_of_iff h]
  simp only [whole_token,exists_eq_right']

end Ecma262.Grammar.Notation

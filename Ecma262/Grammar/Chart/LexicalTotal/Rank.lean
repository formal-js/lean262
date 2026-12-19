module

public import Ecma262.Grammar.Chart.Verify

@[expose] public section

namespace Ecma262.Grammar.Chart.LexicalTotal.Rank

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

/-- Nonterminals which can consume no character in the generated
grammar. The certificate only needs an overestimate of nullability. -/
def nullable : NT → Bool
  | .StringNumericLiteral | .StringIntegerLiteral | .RegularExpressionChars | .RegularExpressionClassChars
  | .RegularExpressionFlags | .UniqueFormalParameters | .FormalParameters | .FunctionBody
  | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
  | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module
  | .TimeSeparator | .Pattern | .Disjunction | .Alternative
  | .RegularExpressionModifiers | .ClassContents | .ClassStringDisjunctionContents | .ClassString => true
  | _ => false

/-- A call that can consume the entire span of its parent must sit
strictly lower in this table. Productive left recursion needs no
same-span dependency. -/
def level : NT → Nat
  | .StrWhiteSpaceChar | .Comment | .MultiLineNotAsteriskChar | .MultiLineNotForwardSlashOrAsteriskChar
  | .SingleLineCommentChar | .IdentifierStartChar | .IdentifierPartChar | .Punctuator
  | .NonDecimalIntegerLiteral | .DecimalIntegerLiteral | .DecimalDigits | .BinaryDigits
  | .OctalDigits | .LegacyOctalLikeDecimalDigits | .HexDigits | .DoubleStringCharacter
  | .SingleStringCharacter | .NonEscapeCharacter | .EscapeCharacter | .NonZeroOctalDigit
  | .RegularExpressionNonTerminator | .Template | .TemplateSubstitutionTail | .TemplateCharacter
  | .NotEscapeSequence | .IdentifierReference | .BindingIdentifier | .LabelIdentifier
  | .PropertyName | .TemplateLiteral | .MetaProperty | .CallExpression
  | .AssignmentPattern | .HoistableDeclaration | .BlockStatement | .LexicalDeclaration
  | .BindingPattern | .ExpressionStatement | .IterationStatement | .CaseClauses
  | .FunctionRestParameter | .MethodDefinition | .ExportFromClause | .ExportSpecifier
  | .Assertion | .Quantifier | .PatternCharacter | .HexLeadSurrogate
  | .HexTrailSurrogate | .HexNonSurrogate | .DecimalEscape | .UnicodePropertyNameCharacter
  | .ClassAtomNoDash | .SingleLineNotAsteriskChar | .SingleLineNotForwardSlashOrAsteriskChar | .WhiteSpaceSequence
  | .SingleLineDelimitedCommentSequence | .ExtendedPatternCharacter | .SourceCharacterIdentityEscape | .ClassControlLetter => 2
  | .StrWhiteSpace | .StrUnsignedDecimalLiteral | .MultiLineCommentChars | .PostAsteriskCommentChars
  | .SingleLineCommentChars | .IdentifierStart | .IdentifierPart | .DecimalLiteral
  | .SignedInteger | .DoubleStringCharacters | .SingleStringCharacters | .CharacterEscapeSequence
  | .LegacyOctalEscapeSequence | .RegularExpressionFirstChar | .RegularExpressionChar | .RegularExpressionClassChar
  | .TemplateCharacters | .NotCodePoint | .CodePoint | .PrimaryExpression
  | .PropertyDefinition | .AssignmentProperty | .Declaration | .BreakableStatement
  | .LexicalBinding | .VariableDeclaration | .SingleNameBinding | .ForBinding
  | .CatchParameter | .ArrowParameters | .ClassTail | .ClassElement
  | .ClassElementName | .AsyncArrowBindingIdentifier | .ImportedBinding | .ExportsList
  | .HourSubcomponents | .Atom | .RegularExpressionModifiers | .RegExpIdentifierStart
  | .RegExpIdentifierPart | .IdentityEscape | .UnicodePropertyNameCharacters | .UnicodePropertyValueCharacter
  | .ClassAtom | .ClassSetCharacter | .SingleLineDelimitedCommentChars | .SingleLinePostAsteriskCommentChars
  | .ExtendedAtom => 3
  | .StrDecimalLiteral | .StrIntegerLiteral | .IdentifierName | .NumericLiteral
  | .EscapeSequence | .RegularExpressionBody | .RegularExpressionFlags | .TemplateEscapeSequence
  | .PropertyDefinitionList | .MemberExpression | .AssignmentPropertyList | .Statement
  | .BindingList | .VariableDeclarationList | .BindingProperty | .BindingElement
  | .ClassElementList | .FieldDefinition | .ImportedDefaultBinding | .ImportSpecifier
  | .Term | .CharacterEscape | .RegExpIdentifierName | .UnicodePropertyName
  | .UnicodePropertyValueCharacters | .NonemptyClassRanges | .NonemptyClassRangesNoDash | .ClassSetOperand
  | .NonEmptyClassString | .FirstCommentLine => 4
  | .StrNumericLiteral | .CommonToken | .RegularExpressionChars | .RegularExpressionClassChars
  | .NewExpression | .StatementListItem | .BindingPropertyList | .LabelledItem
  | .FormalParameter | .ClassBody | .ImportClause | .ImportsList
  | .AtomEscape | .UnicodePropertyValue | .LoneUnicodePropertyNameOrValue | .ClassEscape
  | .ClassUnion | .ClassString | .HTMLCloseComment => 5
  | .InputElementDiv | .InputElementRegExp | .InputElementRegExpOrTemplateTail | .InputElementTemplateTail
  | .InputElementHashbangOrRegExp | .LeftHandSideExpression | .StatementList | .FormalParameterList
  | .PropertySetParameterList | .ModuleItem | .Alternative | .UnicodePropertyValueExpression
  | .ClassSetExpression | .ClassStringDisjunctionContents => 6
  | .StringIntegerLiteral | .UpdateExpression | .DestructuringAssignmentTarget | .BindingElisionElement
  | .FormalParameters | .ScriptBody | .ModuleItemList | .Disjunction
  | .ClassContents => 7
  | .StringNumericLiteral | .UnaryExpression | .AssignmentElement | .BindingElementList
  | .UniqueFormalParameters | .FunctionStatementList | .ClassStaticBlockStatementList | .ModuleBody
  | .Pattern => 8
  | .ExponentiationExpression | .FunctionBody | .ClassStaticBlockBody | .Script => 9
  | .MultiplicativeExpression | .GeneratorBody | .AsyncGeneratorBody | .AsyncFunctionBody
  | .Module => 10
  | .AdditiveExpression | .AssignmentElisionElement => 11
  | .ShiftExpression | .AssignmentElementList => 12
  | .RelationalExpression => 13
  | .EqualityExpression => 14
  | .BitwiseANDExpression => 15
  | .BitwiseXORExpression => 16
  | .BitwiseORExpression => 17
  | .LogicalANDExpression | .CoalesceExpressionHead => 18
  | .LogicalORExpression => 19
  | .ShortCircuitExpression => 20
  | .ConditionalExpression => 21
  | .AssignmentExpression => 22
  | .ArgumentList | .Expression | .ExpressionBody => 23
  | .ElementList | .ConciseBody | .AsyncConciseBody => 25
  | _ => 1


def lexical (nt : NT) : Bool :=
  decide (nt.ctorIdx < NT.IdentifierReference.ctorIdx ∨ NT.Pattern.ctorIdx ≤ nt.ctorIdx)

/-- A lexical call stays lexical. A token child is always lexical,
so nested tokenization cannot reset the input measure indefinitely. -/
def allowed (lex : Bool) : Atom → Bool
  | .call nt _ => !lex || lexical nt
  | .token nt _ => !lex && lexical nt
  | .opt a => allowed lex a
  | _ => true

def emptyAtom : Atom → Bool
  | .opt _ | .look .. | .noLT | .chars [] => true
  | .call nt _ => nullable nt
  | _ => false

def cost : Atom → Nat
  | .opt a => 1 + cost a
  | _ => 1

def width : List Atom → Nat
  | [] => 0
  | a :: more => cost a + width more

def weigh (empty : Bool) (tail : Nat) : Atom → Nat
  | .opt a => 1 + max tail (weigh empty tail a)
  | .call nt _ => 1 + max (if empty then level nt else 0) (if nullable nt then tail else 0)
  | .chars [] | .look .. | .noLT => 1 + tail
  | _ => 1

def credit : List Atom → Nat
  | [] => 0
  | a :: more => weigh (more.all emptyAtom) (credit more) a

/-- The finite certificate covers every generated production, including
both Annex B selections, strict and module code, and Unicode patterns. -/
def checkRule (nt : NT) (r : Rule) : Bool :=
  (!r.rhs.all emptyAtom || nullable nt) && decide (width r.rhs ≤ 14 ∧ credit r.rhs ≤ level nt) &&
    r.rhs.all (allowed false) && (!lexical nt || r.rhs.all (allowed true))

def check (c : Config) (nt : NT) := (productions c nt).all (checkRule nt)

theorem check_all (c : Config) :
    (List.range (NT.ClassControlLetter.ctorIdx + 1)).all (fun i => check c (NT.ofNat i)) := by
  cases c
  rename_i annex modGoal strict unicode _ _
  cases annex <;> cases modGoal <;> cases strict <;> cases unicode <;> rfl

theorem bounds {lex : Bool} (mode : (!lex || lexical nt) = true) (mem : r ∈ productions c nt) :
    r.rhs.all (allowed lex) ∧ (r.rhs.all emptyAtom → nullable nt) ∧
    width r.rhs ≤ 14 ∧ credit r.rhs ≤ level nt := by
  have index : nt.ctorIdx ≤ NT.ClassControlLetter.ctorIdx := by cases nt <;> decide
  have good := List.all_eq_true.mp (check_all c) nt.ctorIdx
    (List.mem_range.mpr (Nat.lt_succ_of_le index))
  rw [show NT.ofNat nt.ctorIdx = nt by cases nt <;> rfl] at good
  unfold check at good
  have ok := List.all_eq_true.mp good r mem
  simp only [checkRule,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at ok
  refine ⟨?_,fun h => ok.1.1.1.resolve_left (by rw [h];decide),ok.1.1.2⟩
  cases lex with
  | false => exact ok.1.2
  | true => exact ok.2.resolve_left (by simp at mode;rw [mode];decide)

theorem level_le (nt : NT) : level nt ≤ 25 := by cases nt <;> decide

theorem credit_le (body : List Atom) : credit body ≤ width body + 25 := by
  induction body with
  | nil => exact Nat.zero_le _
  | cons a body ih =>
    rw [credit,width]
    induction a with
    | opt a next => simp only [weigh,cost]; omega
    | call nt args =>
      have := level_le nt
      simp only [weigh,cost]
      split <;> split <;> omega
    | chars text => cases text <;> simp only [weigh,cost] <;> omega
    | _ => simp only [weigh,cost]; omega

variable {c : Config} {env : Env} {body : List Atom} {src rest : Stream} {lex : Bool}

def size (lex : Bool) : Stream → Nat
  | [] => 0
  | t :: ts => size lex ts + (if lex then 0 else t.text.length) + 1

theorem size_append (xs ys : Stream) :
    size lex (xs ++ ys) = size lex xs + size lex ys := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih => rw [List.cons_append,size,size,ih];omega

theorem size_input (ps : Source) : size true (input ps) = ps.length := by
  induction ps <;> simp_all [input,size]

theorem suffix_size (d : D c env body src rest) : size lex rest ≤ size lex src := by
  obtain ⟨xs,rfl⟩ := d.suffix
  simp [size_append]

theorem allowed_cons : (a::as).all (allowed lex) ↔ allowed lex a ∧ as.all (allowed lex) := by simp

theorem zero (d : Chart.D c env body src rest) (safe : body.all (allowed lex))
    (eq : size lex src = size lex rest) : body.all emptyAtom := by
  induction d with
  | done => rfl
  | @chars _ _ _ ts _ ps proof next ih =>
    have le := suffix_size (lex := lex) next
    subst_vars
    cases ps with
    | nil => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih (allowed_cons.mp safe).2 eq⟩
    | cons p ps => simp only [input,List.map_cons,List.cons_append,size,size_append] at eq; omega
  | word _ next _ | char _ next _ =>
    have le := suffix_size (lex := lex) next
    simp only [size] at eq
    omega
  | noLT _ next ih | look _ next ih | skip next ih =>
    exact Bool.and_eq_true_iff.mpr ⟨rfl,ih (allowed_cons.mp safe).2 eq⟩
  | take _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mp (ih safe eq)).2⟩
  | @call nt r ρ args part ts body rest mem _ sub _ next ih more =>
    obtain ⟨head,tail⟩ := allowed_cons.mp safe
    obtain ⟨inside,nullableRule,_⟩ := bounds (nt := nt) (lex := lex) head mem
    have le := suffix_size (lex := lex) next
    rw [size_append] at eq
    refine Bool.and_eq_true_iff.mpr ⟨nullableRule (ih inside ?_),more tail (by omega)⟩
    rw [size_append]; omega
  | token _ next _ _ => have := suffix_size (lex := lex) next; rw [size] at eq;omega

def height {env : Env} {body : List Atom} {src rest : Grammar.Stream}
    (d : Chart.D c env body src rest) : Nat :=
  match d with
  | .done => 1
  | .chars _ next | .word _ next | .char _ next | .look _ next
  | .noLT _ next | .skip next | .take next => height next + 1
  | .call _ _ sub _ next | .token sub next => max (height sub) (height next) + 1

theorem positive (d : Chart.D c env body src rest) : 0 < height d := by
  cases d <;> simp [height]

/-- Every reduction that leaves the consumed span unchanged decreases
the credit. A strictly shorter span can reset the credit to at most
14 + 25, so a coefficient of 40 suffices. -/
theorem bounded (d : D c env body src rest) (safe : body.all (allowed lex))
    (small : width body ≤ 14) :
    height d ≤ 40 * (size lex src - size lex rest) + credit body + 1 := by
  induction d generalizing lex with
  | done => simp [height,credit]
  | @chars _ _ body ts _ ps proof next ih =>
    have le := suffix_size (lex := lex) next
    have costBound := credit_le body
    rw [width] at small
    have len := ih (allowed_cons.mp safe).2 (by omega)
    subst_vars
    cases ps <;>
      simp only [height,input,List.map_nil,List.nil_append,List.map_cons,List.cons_append,
        size,size_append,credit,weigh] <;> omega
  | @word _ _ body _ _ _ _ next ih | @char _ body _ _ _ _ _ next ih =>
    have le := suffix_size (lex := lex) next
    have costBound := credit_le body
    rw [width] at small
    have len := ih (allowed_cons.mp safe).2 (by omega)
    simp only [height,size,credit,weigh]
    omega
  | noLT _ next ih | look _ next ih | skip next ih =>
    rw [width] at small
    have len := ih (allowed_cons.mp safe).2 (by omega)
    simp only [height,credit,weigh]
    omega
  | take _ ih =>
    rw [width,cost] at small
    have len := ih (lex := lex) safe (by rw [width]; omega)
    rw [credit] at len
    simp only [height,credit,weigh]
    omega
  | @call nt r ρ args part ts body rest mem _ sub _ next ih more =>
    obtain ⟨head,tail⟩ := allowed_cons.mp safe
    obtain ⟨inside,eps,short,low⟩ := bounds (nt := nt) (lex := lex) head mem
    have right := suffix_size (lex := lex) next
    have left := suffix_size (lex := lex) sub
    rw [width] at small
    have below := ih inside short
    have after := more tail (by omega)
    have cap := credit_le body
    have lim := level_le nt
    rw [height,Nat.add_le_add_iff_right,Nat.max_le]
    constructor
    · by_cases h : size lex ts = size lex rest
      · rw [credit,weigh,ite_eq_left (zero next tail h)]
        omega
      · omega
    · by_cases h : size lex (part ++ ts) = size lex ts
      · rw [credit,weigh,ite_eq_left (eps (zero sub inside h))]
        omega
      · omega
  | @token ρ nt args body ts rest t sub next ih more =>
    obtain ⟨head,tail⟩ := allowed_cons.mp safe
    simp only [allowed,Bool.and_eq_true,Bool.not_eq_true'] at head
    obtain ⟨rfl,lexicalNT⟩ := head
    have below := ih (lex := true) (by simp [allowed,lexicalNT]) (by simp [width,cost])
    have right := suffix_size (lex := false) next
    have cap := credit_le body
    have lim := credit_le [.call nt args]
    rw [width] at small
    have after := more tail (by omega)
    rw [size_input] at below
    simp only [height,size,Bool.false_eq_true,↓reduceIte,width,cost] at *
    omega

end Ecma262.Grammar.Chart.LexicalTotal.Rank

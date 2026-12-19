module

public import Ecma262.Runtime.SourceAgreement.Blocks.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar ParseFailure

/-- Nonterminals at the top level of a statement or module item that
cannot start on any of the three punctuation tokens. -/
def excluded := [NT.VariableStatement,.IfStatement,.BreakableStatement,.ContinueStatement,
  .BreakStatement,.ReturnStatement,.WithStatement,.LabelledStatement,.ThrowStatement,
  .TryStatement,.DebuggerStatement,.Declaration,.ImportDeclaration,.ExportDeclaration]

private def closedSet := excluded ++ [
  .IterationStatement,.DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement,
  .SwitchStatement,.LabelIdentifier,.Identifier,.IdentifierName,.IdentifierStart,
  .IdentifierStartChar,.UnicodeIDStart,.HoistableDeclaration,.FunctionDeclaration,
  .GeneratorDeclaration,.AsyncFunctionDeclaration,.AsyncGeneratorDeclaration,.ClassDeclaration,
  .LexicalDeclaration,.LetOrConst,.UsingDeclaration,.AwaitUsingDeclaration,
  .CoverAwaitExpressionAndAwaitUsingDeclarationHead]

set_option maxRecDepth 8192

private theorem closed (c : Config) (point : p = 123 ∨ p = 125 ∨ p = (59 : CodePoint)) :
    Closed c closedSet p := by
  cases c with
  | mk annex _ strict _ _ _ => rcases point with rfl|rfl|rfl <;> cases annex <;> cases strict <;> rfl

private theorem noEmpty (closed : Closed c ns p)
    (d : Derivation c (productions c) ρ body ts rest)
    (first : excludesFirst ns p body) (eq : ts = []) : False := by
  induction d with
  | done => contradiction
  | @chars _ _ _ _ _ ps h next ih =>
    have parts := List.append_eq_nil_iff.mp eq
    have nil : ps = [] := by simpa [input] using parts.1
    rw [←h,nil] at first
    exact ih first parts.2
  | word | char | token => contradiction
  | noLT _ _ ih | look _ _ ih => exact ih first eq
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp first).2 eq
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp first).1 eq
  | call mem _ _ _ _ ih _ =>
    have rules := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp first)
    exact ih (List.all_eq_true.mp rules _ mem) eq

theorem impossible (bad : nt ∈ excluded) (mem : r ∈ productions c nt)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (ok : punctuation ts) : False := by
  have rule {p : CodePoint} (point : p = 123 ∨ p = 125 ∨ p = 59) :
      excludesFirst closedSet p r.rhs := List.all_eq_true.mp
    (List.all_eq_true.mp (closed c point) nt (List.mem_append_left _ bad)) _ mem
  cases ts with
  | nil => exact noEmpty (closed c (.inr (.inr rfl))) d (rule (.inr (.inr rfl))) rfl
  | cons t ts =>
    have start {p : CodePoint} (point : p = 123 ∨ p = 125 ∨ p = 59) (h : t.text = [p]) :=
      Closed.noStart (closed c point) d (rule point) rfl h
    rcases ok t (.head _) with h|h|h
    · exact start (.inl rfl) h
    · exact start (.inr (.inl rfl)) h
    · exact start (.inr (.inr rfl)) h


private def expression : List NT :=
  [.AdditiveExpression,.ArrayLiteral,.ArrowFunction,.ArrowParameters,
   .AssignmentExpression,.AsyncArrowFunction,.AsyncFunctionExpression,.AsyncGeneratorExpression,
   .BinaryIntegerLiteral,.BindingIdentifier,.BitwiseANDExpression,.BitwiseORExpression,
   .BitwiseXORExpression,.BooleanLiteral,.CallExpression,.ClassExpression,
   .CoalesceExpression,.CoalesceExpressionHead,.ConditionalExpression,.CoverAwaitExpressionAndAwaitUsingDeclarationHead,
   .CoverCallExpressionAndAsyncArrowHead,.CoverParenthesizedExpressionAndArrowParameterList,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.EqualityExpression,.ExponentiationExpression,
   .Expression,.ExpressionStatement,.FunctionExpression,.GeneratorExpression,
   .HexIntegerLiteral,.Identifier,.IdentifierName,.IdentifierReference,
   .IdentifierStart,.IdentifierStartChar,.ImportCall,.ImportMeta,
   .LeftHandSideExpression,.LegacyOctalIntegerLiteral,.Literal,.LogicalANDExpression,
   .LogicalORExpression,.MemberExpression,.MetaProperty,.MultiplicativeExpression,
   .NewExpression,.NewTarget,.NoSubstitutionTemplate,.NonDecimalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.NonZeroDigit,.NullLiteral,.NumericLiteral,
   .ObjectLiteral,.OctalIntegerLiteral,.OptionalExpression,.PrimaryExpression,
   .PrivateIdentifier,.RegularExpressionLiteral,.RelationalExpression,.ShiftExpression,
   .ShortCircuitExpression,.StringLiteral,.SubstitutionTemplate,.SuperCall,
   .SuperProperty,.TemplateHead,.TemplateLiteral,.UnaryExpression,
   .UnicodeIDStart,.UpdateExpression,.YieldExpression]


private theorem closeExpression (c : Config) (point : p = 125 ∨ p = (59 : CodePoint)) :
    Closed c expression p := by rcases point with rfl|rfl <;> rfl

/-- The expression-statement lookahead excludes a left brace. Right
brace and semicolon cannot start an expression in the first place. -/
theorem noExpression (mem : r ∈ productions c .ExpressionStatement)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (ok : punctuation ts) : False := by
  have rule {p : CodePoint} (point : p = 125 ∨ p = 59) :=
    List.all_eq_true.mp (List.all_eq_true.mp (closeExpression c point)
      .ExpressionStatement (by decide)) _ mem
  change r ∈ rulesExpressionStatement at mem
  rw [rulesExpressionStatement,List.mem_singleton] at mem
  subst r
  cases ts with
  | nil => exact noEmpty (closeExpression c (.inr rfl)) d (rule (.inr rfl)) rfl
  | cons t ts =>
    rcases ok t (.head _) with h|h|h
    · cases d with
      | look denied _ => simp [ahead,h] at denied; exact denied rfl
    · exact Closed.noStart (closeExpression c (.inl rfl)) d (rule (.inl rfl)) rfl h
    · exact Closed.noStart (closeExpression c (.inr rfl)) d (rule (.inr rfl)) rfl h

end Ecma262.Runtime.SourceAgreement.Blocks

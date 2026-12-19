import Ecma262.Grammar.ParseFailure.First
import Checks.ASI

namespace Checks.ParseFailure
open Ecma262 Ecma262.Grammar Ecma262.Grammar.ASI Ecma262.Grammar.ParseFailure

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The lists are only proposed certificates. The kernel checks their
closure against every applicable generated grammar alternative below. -/
def atSign : List NT := [
  .InputElementHashbangOrRegExp, .WhiteSpace, .LineTerminator, .Comment, .CommonToken,
  .HashbangComment, .RegularExpressionLiteral, .MultiLineComment, .SingleLineComment,
  .IdentifierName, .PrivateIdentifier, .Punctuator, .NumericLiteral, .StringLiteral, .Template,
  .IdentifierStart, .OptionalChainingPunctuator, .OtherPunctuator, .DecimalLiteral,
  .DecimalBigIntegerLiteral, .NonDecimalIntegerLiteral, .LegacyOctalIntegerLiteral,
  .NoSubstitutionTemplate, .TemplateHead, .IdentifierStartChar, .DecimalIntegerLiteral,
  .NonZeroDigit, .BinaryIntegerLiteral, .OctalIntegerLiteral, .HexIntegerLiteral, .UnicodeIDStart,
  .DecimalDigit, .NonOctalDecimalIntegerLiteral]

def closeParen : List NT := [
  .ScriptBody, .WhiteSpace, .LineTerminator, .Comment, .HashbangComment, .HTMLCloseComment,
  .StatementList, .MultiLineComment, .SingleLineComment, .WhiteSpaceSequence,
  .SingleLineDelimitedCommentSequence, .StatementListItem, .SingleLineDelimitedComment, .Statement,
  .Declaration, .BlockStatement, .VariableStatement, .EmptyStatement, .ExpressionStatement,
  .IfStatement, .BreakableStatement, .ContinueStatement, .BreakStatement, .ReturnStatement,
  .WithStatement, .LabelledStatement, .ThrowStatement, .TryStatement, .DebuggerStatement,
  .HoistableDeclaration, .ClassDeclaration, .LexicalDeclaration, .Block, .Expression,
  .IterationStatement, .SwitchStatement, .LabelIdentifier, .FunctionDeclaration,
  .GeneratorDeclaration, .AsyncFunctionDeclaration, .AsyncGeneratorDeclaration, .LetOrConst,
  .UsingDeclaration, .AwaitUsingDeclaration, .AssignmentExpression, .DoWhileStatement,
  .WhileStatement, .ForStatement, .ForInOfStatement, .Identifier,
  .CoverAwaitExpressionAndAwaitUsingDeclarationHead, .ConditionalExpression, .YieldExpression,
  .ArrowFunction, .AsyncArrowFunction, .LeftHandSideExpression, .IdentifierName,
  .ShortCircuitExpression, .ArrowParameters, .CoverCallExpressionAndAsyncArrowHead, .NewExpression,
  .CallExpression, .OptionalExpression, .IdentifierStart, .LogicalORExpression, .CoalesceExpression,
  .BindingIdentifier, .CoverParenthesizedExpressionAndArrowParameterList, .MemberExpression,
  .SuperCall, .ImportCall, .IdentifierStartChar, .LogicalANDExpression, .CoalesceExpressionHead,
  .PrimaryExpression, .SuperProperty, .MetaProperty, .UnicodeIDStart, .BitwiseORExpression,
  .IdentifierReference, .Literal, .ArrayLiteral, .ObjectLiteral, .FunctionExpression,
  .ClassExpression, .GeneratorExpression, .AsyncFunctionExpression, .AsyncGeneratorExpression,
  .RegularExpressionLiteral, .TemplateLiteral, .NewTarget, .ImportMeta, .BitwiseXORExpression,
  .NullLiteral, .BooleanLiteral, .NumericLiteral, .StringLiteral, .NoSubstitutionTemplate,
  .SubstitutionTemplate, .BitwiseANDExpression, .DecimalLiteral, .DecimalBigIntegerLiteral,
  .NonDecimalIntegerLiteral, .LegacyOctalIntegerLiteral, .TemplateHead, .EqualityExpression,
  .DecimalIntegerLiteral, .NonZeroDigit, .BinaryIntegerLiteral, .OctalIntegerLiteral,
  .HexIntegerLiteral, .RelationalExpression, .DecimalDigit, .NonOctalDecimalIntegerLiteral,
  .ShiftExpression, .PrivateIdentifier, .AdditiveExpression, .MultiplicativeExpression,
  .ExponentiationExpression, .UnaryExpression, .UpdateExpression]

theorem badLexeme : Closed {} atSign 64 := by decide +kernel
theorem badStart : Closed {} closeParen 41 := by decide +kernel

/-- No lexical goal can be chosen arbitrarily to skip an initial @.
This rejects every continuation, without trying to translate any nodes. -/
theorem illegal_at (tail : Source) : ParseFailure {} .Script [] (64 :: tail) := by
  refine Dead.next (by intro h; contradiction) ?_
  intro t move
  cases move with
  | discard _ step _ | emit _ _ step _ =>
    exact False.elim (Closed.noLexical badLexeme (nt := .InputElementHashbangOrRegExp)
      (tail := tail) (by decide) step.recognized)

def close : Token := {text := [41]}

theorem noTrivia : ¬trivia {} [41] rest := by
  intro h
  rcases h with h|h|h|h|h <;> exact Closed.noLexical badStart (by decide) h

theorem closeRecognized : lexical {} .InputElementHashbangOrRegExp [41] [] := by
  refine ⟨Derivation.call (part := input [41]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [41]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [41]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [41]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [41]) (ts := []) rfl .done) rfl .done

theorem closeMove :
    Move {} .Script [] (start .Script [41]) ((start .Script [41]).emit false [41] []) := by
  refine .emit (r := false) (tail := false) (.inl rfl) (by simp) ?_ noTrivia
  exact ⟨rfl, by decide, closeRecognized,fun _ _ => Nat.zero_le _,
    fun num => False.elim (Closed.noLexical badStart (nt := .NumericLiteral) (by decide) num)⟩

theorem noScript (p : Parse {} .Script [] (close :: rest)) : False := by
  obtain ⟨r,mem,⟨d⟩⟩ := Checks.ASI.topRule p
  change r ∈ rulesScript at mem
  simp only [rulesScript,List.mem_singleton] at mem
  subst r
  cases d with
  | skip next => cases next
  | take next => exact Closed.noStart badStart next (by decide) rfl rfl

theorem noInsertion (s : Steps {} .Script [] [] [close] (semi :: close :: rest)
    (true :: false :: marks) rs) : False := by
  cases s with
  | insert site _ =>
    cases site <;> simp [close,afterRightParen,insertSemicolon] at *

/-- A leading ')' is a lexical token, but no ScriptBody can start with
it and ASI cannot precede it. Check both mask choices and both EOF cases. -/
theorem lone_close : ParseFailure {} .Script [] [41] := by
  refine Dead.next (by decide) ?_
  intro t move
  cases move with
  | discard _ _ skip => exact False.elim (noTrivia skip)
  | @emit inserted _ _ chunk rest _ _ step _ =>
    have len : rest.length < 1 := shorter step
    have endOfInput : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    have shape : [41] = chunk ++ [] := step.parts
    rw [List.append_nil] at shape
    subst chunk
    cases inserted with
    | false =>
      refine Dead.eof rfl ?_ ?_
      · intro p _; exact noScript (rest := []) p
      · intro p _; exact noScript (rest := [semi]) p
    | true =>
      refine Dead.eof rfl ?_ ?_
      · intro p steps; exact noInsertion (rest := []) (marks := []) steps
      · intro p steps; exact noInsertion (rest := [semi]) (marks := [true]) steps

theorem singleWord (sub : Derivation c g ρ [.word word] ts rest) (role : SemicolonRole) :
    roles role sub = [role] := by
  cases sub with
  | word _ next => cases next; rfl

theorem emptyRoles (p : Parse {} .EmptyStatement [] ts) :
    roles .other p = [.emptyStatement] := by
  cases p with
  | call rule _ sub _ next =>
    change _ ∈ rulesEmptyStatement at rule
    simp only [rulesEmptyStatement,List.mem_singleton] at rule
    subst_vars
    cases next
    change roles .emptyStatement sub ++ [] = _
    rw [singleWord]; rfl

def emptyStmt : Parse {} .EmptyStatement [] [semi] :=
  .call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl .done

/-- Strict improvement over cannotParse: arbitrary insertion gives a
complete grammar derivation, but that semicolon is an EmptyStatement. -/
theorem protected_empty :
    ParseFailure {} .EmptyStatement [] [] ∧ ¬ cannotParse {} .EmptyStatement [] [] := by
  constructor
  · refine Dead.eof rfl ?_ ?_
    · intro p _
      obtain ⟨r,mem,⟨d⟩⟩ := Checks.ASI.topRule p
      change r ∈ rulesEmptyStatement at mem
      simp only [rulesEmptyStatement,List.mem_singleton] at mem
      subst r
      change Derivation _ _ _ [.word [59]] [] [] at d
      cases d
    · intro p steps
      exact (steps.protected (i := 0) rfl).1 (by rw [emptyRoles]; rfl)
  · intro impossible
    exact impossible [] [] [semi] .endOfInput (.insert rfl .nil) ⟨emptyStmt⟩

theorem debugger_not_rejected :
    ¬ ParseFailure {} .Script [] Checks.ASI.debuggerToken.text :=
  TextDerivation.excludes_failure (.asi Checks.ASI.SourceCheck.source_to_script)

end Checks.ParseFailure

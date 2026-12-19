module

public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Terminator
open ASI ParseFailure

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Nonterminals reached at the start of any atom protected by a
no-LineTerminator restriction. The closure check also descends from
the syntactic token categories into the lexical grammar. -/
private def excluded : List NT :=
  [.BindingList,.ForBinding,.LabelIdentifier,.Expression,.AssignmentExpression,
   .ClassElementName,.AsyncArrowBindingIdentifier,.ArrowFormalParameters,.LexicalBinding,
   .BindingIdentifier,.BindingPattern,.Identifier,.ConditionalExpression,
   .YieldExpression,.ArrowFunction,.AsyncArrowFunction,.LeftHandSideExpression,
   .PropertyName,.PrivateIdentifier,.ObjectBindingPattern,.ArrayBindingPattern,
   .IdentifierName,.ShortCircuitExpression,.ArrowParameters,
   .CoverCallExpressionAndAsyncArrowHead,.NewExpression,.CallExpression,
   .OptionalExpression,.LiteralPropertyName,.ComputedPropertyName,.IdentifierStart,
   .LogicalORExpression,.CoalesceExpression,
   .CoverParenthesizedExpressionAndArrowParameterList,.MemberExpression,.SuperCall,
   .ImportCall,.StringLiteral,.NumericLiteral,.IdentifierStartChar,.LogicalANDExpression,
   .CoalesceExpressionHead,.PrimaryExpression,.SuperProperty,.MetaProperty,
   .DecimalLiteral,.DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,
   .LegacyOctalIntegerLiteral,.UnicodeIDStart,.BitwiseORExpression,.IdentifierReference,
   .Literal,.ArrayLiteral,.ObjectLiteral,.FunctionExpression,.ClassExpression,
   .GeneratorExpression,.AsyncFunctionExpression,.AsyncGeneratorExpression,
   .RegularExpressionLiteral,.TemplateLiteral,.NewTarget,.ImportMeta,
   .DecimalIntegerLiteral,.NonZeroDigit,.BinaryIntegerLiteral,.OctalIntegerLiteral,
   .HexIntegerLiteral,.BitwiseXORExpression,.NullLiteral,.BooleanLiteral,
   .NoSubstitutionTemplate,.SubstitutionTemplate,.DecimalDigit,
   .NonOctalDecimalIntegerLiteral,.BitwiseANDExpression,.TemplateHead,.EqualityExpression,
   .RelationalExpression,.ShiftExpression,.AdditiveExpression,.MultiplicativeExpression,
   .ExponentiationExpression,.UnaryExpression,.UpdateExpression,
   .CoverAwaitExpressionAndAwaitUsingDeclarationHead]

private theorem closed (c : Config) : Closed c excluded 125 = true := by
  rcases c with ⟨_|_,_,_|_,_,_,_⟩ <;> rfl

private def protectedStart : Atom → List Atom → Bool
  | .noLT,a :: _ => excludesFirst excluded 125 [a]
  | _,_ => true

private def guarded : List Atom → Bool
  | [] => true
  | a :: more => protectedStart a more && guarded more

private theorem rules (c : Config) (nt : NT) :
    (productions c nt).all (fun r => guarded r.rhs) := by
  cases nt <;> first | rfl | (rcases c with ⟨_|_,_|_,_|_,_|_,_,_⟩ <;> rfl)

private theorem empty_step (past : Derives c env [a] (t :: rest) (t :: rest))
    (text : t.text = 125 :: ps) (ok : excludesFirst excluded 125 (a :: body)) :
    excludesFirst excluded 125 body := by
  obtain ⟨d⟩ := past
  have no : ¬excludesFirst excluded 125 [a] := fun deny =>
    Closed.noStart (closed c) d deny rfl text
  cases a with
  | opt item =>
    cases item <;> try contradiction
    exact (Bool.and_eq_true_iff.mp ok).2
  | chars xs => cases xs with
    | nil => exact ok
    | cons => exact False.elim (no ok)
  | word xs => cases xs with
    | nil => contradiction
    | cons => exact False.elim (no ok)
  | noLT | look => exact ok
  | _ => exact False.elim (no ok)

private theorem impossible (path : Reaches c t rest env parent body before role gap kind)
    (text : t.text = 125 :: ps) (atStart : before = []) (plain : gap = false)
    (ok : excludesFirst excluded 125 body) : False := by
  induction path with
  | word h => rw [← h,text] at ok; contradiction
  | token lex =>
    obtain ⟨d⟩ := lex
    exact Closed.noStart (closed c) d ok (t := ⟨[125],false,[]⟩)
      (tail := input ps) (by rw [text];rfl) rfl
  | prior past _ ih =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp atStart
    exact ih rfl plain (empty_step past text ok)
  | @take _ _ a _ _ _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih atStart plain (Bool.and_eq_true_iff.mp ok).1
  | call mem _ _ _ ih =>
    exact ih atStart plain (List.all_eq_true.mp
      (List.all_eq_true.mp (closed c) _ (List.contains_iff_mem.mp ok)) _ mem)
  | restricted => contradiction

private theorem no_gap (path : Reaches c t rest env parent body before role gap kind)
    (text : t.text = 125 :: ps) (yes : gap = true) (ok : guarded body) : False := by
  induction path with
  | word | token => contradiction
  | prior _ _ ih => exact ih yes (Bool.and_eq_true_iff.mp ok).2
  | @take _ _ a _ _ _ _ _ _ ih => exact ih yes (by cases a <;> rfl)
  | call mem _ _ _ ih => exact ih yes (List.all_eq_true.mp (rules c _) _ mem)
  | restricted first => exact impossible first text rfl rfl (Bool.and_eq_true_iff.mp ok).1

/-- A right brace cannot be the first token following a restricted
gap. This includes every template continuation beginning with a right
brace, irrespective of earlier await covers or line terminators. -/
theorem no_restriction (head : t.text.head? = some 125) :
    ¬restrictedToken c goal args before t rest := by
  obtain ⟨ps,text⟩ := List.head?_eq_some_iff.mp head
  rintro ⟨_,_,path⟩
  exact no_gap path text rfl rfl

end Ecma262.Grammar.Chart.Prefix.Terminator

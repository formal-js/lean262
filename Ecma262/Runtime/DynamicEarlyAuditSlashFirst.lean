module

public import Ecma262.Grammar.ParseFailure.First
public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Slash
open Grammar LexicalAudit ParseFailure

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private def lexicalStarts : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NoSubstitutionTemplate,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .StringLiteral,.TemplateHead,.TemplateMiddle,.TemplateTail,.UnicodeIDStart]

/-- Productions reachable while seeking the first token of the divisor.
This includes the lexical subgrammar of actual token atoms. -/
private def starts : List NT := lexicalStarts ++
  [.RegularExpressionLiteral,.ArrayLiteral,.AsyncFunctionExpression,.AsyncGeneratorExpression,
   .CallExpression,.ClassExpression,.CoverAwaitExpressionAndAwaitUsingDeclarationHead,
   .CoverCallExpressionAndAsyncArrowHead,.CoverParenthesizedExpressionAndArrowParameterList,
   .ExponentiationExpression,.FunctionExpression,.GeneratorExpression,.Identifier,
   .IdentifierReference,.ImportCall,.ImportMeta,.LeftHandSideExpression,.Literal,
   .MemberExpression,.MetaProperty,.NewExpression,.NewTarget,.ObjectLiteral,.OptionalExpression,
   .PrimaryExpression,.SubstitutionTemplate,.SuperCall,.SuperProperty,.TemplateLiteral,
   .UnaryExpression,.UpdateExpression]

private theorem closed (c : Config) : Closed c starts 42 ∧ Closed c starts 59 := by
  rcases c with ⟨_|_,_,_|_,_,_,_⟩ <;> exact ⟨rfl,rfl⟩

def StartsOperand (ts : Grammar.Stream) : Prop :=
  ∀ t more, ts = t :: more → (∀ tail, t.text ≠ 42 :: tail) ∧ t.text ≠ [59]

theorem operand (d : Derivation c (productions c) env
    (.call .ExponentiationExpression args :: body) ts rest) : StartsOperand ts := by
  intro t more eq
  exact ⟨fun _ e => Closed.noStart (closed c).1 d rfl eq e,
    fun e => Closed.noStart (closed c).2 d rfl eq e⟩

private theorem regexp_size (d : Derivation c (productions c) env
    [.call .RegularExpressionLiteral args] ts rest) : 2 ≤ ts.length := by
  cases d with
  | @call _ row _ _ part suffix _ _ mem _ sub _ _ =>
    obtain rfl := List.mem_singleton.mp (show row ∈ rulesRegularExpressionLiteral from mem)
    generalize eq : part ++ suffix = whole at sub ⊢
    cases sub with
    | @chars _ _ _ _ _ ps w after =>
      cases after with
      | call _ _ _ _ after =>
        cases after with
        | @chars _ _ _ _ _ qs v _ =>
          have hp := congrArg List.length w
          have hq := congrArg List.length v
          simp only [List.length_map,List.length_cons,List.length_nil] at hp hq
          simp only [List.length_append,input,List.length_map]
          omega

/-- A bare slash can come only from a literal word in the syntactic
grammar, not from a lexical atom such as a RegularExpressionLiteral. -/
theorem token (ok : syntaxAtoms (.token nt args))
    (d : Derivation c (productions c) env [.call nt args] (input text) []) :
    text ≠ [47] := by
  rintro rfl
  by_cases reg : nt = .RegularExpressionLiteral
  · subst nt
    have size := regexp_size d
    contradiction
  have mem : nt ∈ lexicalStarts := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  exact Closed.noStart (show Closed c lexicalStarts 47 from rfl) d
    (List.contains_iff_mem.mpr mem) (t := ⟨[47],false,[]⟩) (tail := []) (suffix := []) rfl rfl

end Ecma262.Runtime.DynamicEarlyAudit.Slash

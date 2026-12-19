module

public import Ecma262.Grammar.LexicalDeterminism.Allow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit Chart.Failure

private def excludesSemi : List NT :=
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

set_option maxRecDepth 8192 in
private theorem semi_closed (c : Config) : ParseFailure.Closed c excludesSemi 59 = true := by rfl

private theorem no_expression (d : Parse c .ExpressionStatement args (semi :: ts)) : False :=
  ParseFailure.Closed.noStart (semi_closed c) d
    (List.contains_iff_mem.mpr (by decide)) (suffix := []) rfl rfl

/-- Evidence carried down the two completed parses as identical
prefixes are stripped. The complete grammar parse is retained for
the final check on a proposed end-of-input insertion. -/
def Completes (c : Config) (goal : NT) (args : List Argument) (before xs : Stream)
    (ms : List Bool) : Prop :=
  ∃ output rs, Steps c goal args before xs output ms rs ∧
    Paths c goal args before output rs ∧ Nonempty (Parse c goal args (before ++ output))

theorem Completes.next (h : Completes c goal args before (t :: xs) (emitMask i ++ ms)) :
    Completes c goal args (before ++ emitTokens i t) xs ms := by
  obtain ⟨_,_,steps,paths,parse⟩ := h
  cases i with
  | false =>
    cases steps with
    | copy _ next =>
      exact ⟨_,_,next,paths.tail,by simpa [emitTokens] using parse⟩
  | true =>
    cases steps with
    | insert _ next =>
      exact ⟨_,_,next,by simpa [emitTokens] using paths.tail.tail,by simpa [emitTokens] using parse⟩

theorem Completes.eof (a : Completes c goal args before [] ms)
    (b : Completes c goal args before [] ns) : ms = ns := by
  obtain ⟨_,_,first,_,p⟩ := a
  obtain ⟨_,_,second,_,q⟩ := b
  cases first <;> cases second
  · rfl
  · exact False.elim (‹¬ Nonempty (Parse c goal args before)› (by simpa using p))
  · exact False.elim (‹¬ Nonempty (Parse c goal args before)› (by simpa using q))
  · rfl

private def token (pending chunk : Source) : Token := ⟨chunk,containsLT pending,pending⟩

private theorem opposite (syn : syntactic goal = true)
    (ctx : lexicalContext c goal args before first r t)
    (step : Longest c (chooseGoal first r t) src chunk tail)
    (a : Scan c false [] gs tail xs)
    (x : Completes c goal args before (token pending chunk :: xs) (false :: ms))
    (probe : lookaheadAtInsertion c goal args before first pending src other)
    (parts : src = other ++ rest) (b : Scan c false [] hs rest ys)
    (y : Completes c goal args before (token pending other :: ys) (true :: false :: ns)) :
    False := by
  obtain ⟨_,_,copy,paths,_⟩ := x
  cases copy with
  | copy keep next =>
    obtain ⟨_,ok⟩ := paths.first
    have possible := show allowed c goal args before (token pending chunk) _ from ⟨_,_,_,ok⟩
    have eq := lookaheadAtInsertion.fixed ctx step possible probe
    subst other
    have same := List.append_cancel_left (step.parts.symm.trans parts)
    subst rest
    obtain ⟨_,_,insert,paths',⟨full⟩⟩ := y
    cases insert with
    | insert site _ =>
      have agree := scan_observations a b (token pending chunk)
      cases site with
      | restricted permitted allowed =>
        exact keep (restricted_forces syn paths' permitted allowed agree.symm)
      | offending bad _ =>
        rcases allow_after syn ok next with allowed|⟨rfl,rfl⟩
        · exact bad (allow_transport syn allowed agree)
        · exact no_expression full

/-- Simultaneously compare both scans at every maximal input element.
Identical emission choices force the same next cursor. A first differing
choice would have to be both mandatory and forbidden at that position. -/
theorem deterministic (syn : syntactic goal = true)
    (a : Lexed c goal args before first pending gs src xs ms)
    (b : Lexed c goal args before first pending hs src ys ns)
    (x : Completes c goal args before xs ms)
    (y : Completes c goal args before ys ns) : xs = ys ∧ ms = ns := by
  induction a generalizing hs ys ns with
  | eof =>
    cases b with
    | eof => exact ⟨rfl,x.eof y⟩
    | discard _ step _ _ | emit _ _ step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
  | discard _ step skip next ih =>
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard _ other _ more =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees step other skip
      exact ih more x y
    | emit _ _ other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees step other skip
      exact False.elim (keep skip)
  | @emit i _ _ _ _ _ _ _ _ _ _ _ ctx probe step keep next ih =>
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard _ other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other step skip
      exact False.elim (keep skip)
    | @emit j _ _ _ _ _ _ _ _ _ _ _ ctx' probe' other _ more =>
      by_cases eq : i = j
      · subst j
        rw [ctx.unique ctx'] at step
        obtain ⟨rfl,rfl⟩ := step.unique other
        obtain ⟨rfl,rfl⟩ := ih more x.next y.next
        exact ⟨rfl,rfl⟩
      · cases i <;> cases j <;> try contradiction
        · exact False.elim (opposite syn ctx step next.scan x (probe' rfl) other.parts more.scan y)
        · exact False.elim (opposite syn ctx' other more.scan y (probe rfl) step.parts next.scan x)

theorem unique_tokens (syn : syntactic goal = true)
    (a : Lexed c goal args [] first [] gs src xs ms)
    (b : Lexed c goal args [] first [] hs src ys ns)
    (p : Parse c goal args us) (q : Parse c goal args vs)
    (x : Steps c goal args [] xs us ms (roles .other p))
    (y : Steps c goal args [] ys vs ns (roles .other q)) : xs = ys ∧ ms = ns :=
  deterministic syn a b ⟨_,_,x,full_paths syn p,⟨p⟩⟩ ⟨_,_,y,full_paths syn q,⟨q⟩⟩

end Ecma262.Grammar.LexicalDeterminism

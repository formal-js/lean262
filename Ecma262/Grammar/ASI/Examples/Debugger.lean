module

public import Ecma262.Grammar.ASI.Examples

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Examples.Debugger
open ParseFailure

private def start : NT → Bool
  | .AdditiveExpression | .ArrayLiteral | .ArrowFunction | .ArrowParameters
  | .AssignmentExpression | .AsyncArrowFunction | .AsyncFunctionDeclaration
  | .AsyncFunctionExpression | .AsyncGeneratorDeclaration | .AsyncGeneratorExpression
  | .AwaitUsingDeclaration | .BindingIdentifier | .BitwiseANDExpression | .BitwiseORExpression
  | .BitwiseXORExpression | .Block | .BlockStatement | .BreakStatement | .BreakableStatement
  | .CallExpression | .ClassDeclaration | .ClassExpression | .CoalesceExpression
  | .CoalesceExpressionHead | .ConditionalExpression | .ContinueStatement
  | .CoverAwaitExpressionAndAwaitUsingDeclarationHead | .CoverCallExpressionAndAsyncArrowHead
  | .CoverParenthesizedExpressionAndArrowParameterList | .DebuggerStatement | .Declaration
  | .DoWhileStatement | .EmptyStatement | .EqualityExpression | .ExponentiationExpression
  | .Expression | .ExpressionStatement | .ForInOfStatement | .ForStatement
  | .FunctionDeclaration | .FunctionExpression | .GeneratorDeclaration | .GeneratorExpression
  | .HoistableDeclaration | .Identifier | .IdentifierReference | .IfStatement | .ImportCall
  | .ImportMeta | .IterationStatement | .LabelIdentifier | .LabelledStatement
  | .LeftHandSideExpression | .LetOrConst | .LexicalDeclaration | .Literal
  | .LogicalANDExpression | .LogicalORExpression | .MemberExpression | .MetaProperty
  | .MultiplicativeExpression | .NewExpression | .NewTarget | .ObjectLiteral
  | .OptionalExpression | .PrimaryExpression | .RelationalExpression | .ReturnStatement
  | .ScriptBody | .ShiftExpression | .ShortCircuitExpression | .Statement
  | .StatementList | .StatementListItem | .SubstitutionTemplate | .SuperCall | .SuperProperty
  | .SwitchStatement | .TemplateLiteral | .ThrowStatement | .TryStatement | .UnaryExpression
  | .UpdateExpression | .UsingDeclaration | .VariableStatement | .WhileStatement
  | .WithStatement | .YieldExpression => true
  | _ => false

private def excluded : List NT := [.PrivateIdentifier,.RegularExpressionLiteral,.NoSubstitutionTemplate,.TemplateHead,
  .NullLiteral,.BooleanLiteral,.StringLiteral,.NumericLiteral,.DecimalLiteral,.DecimalIntegerLiteral,
  .DecimalDigit,.DecimalBigIntegerLiteral,.NonZeroDigit,.NonDecimalIntegerLiteral,.BinaryIntegerLiteral,
  .OctalIntegerLiteral,.HexIntegerLiteral,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral]

private theorem noD : Closed {} excluded 100 := by decide +kernel

def keyword : Token := ⟨[100,101,98,117,103,103,101,114],false,[]⟩

private def starts : List Atom → Bool
  | .call nt _ :: _ => start nt
  | .token nt _ :: _ => excluded.contains nt
  | .word w :: rest => w != keyword.text.map Fin.val ||
    match rest with | [.word [59]] => true | _ => false
  | .look .. :: rest => starts rest
  | _ => false

private def valid (nt : NT) : Bool :=
  !start nt || nt == .Identifier || (productions {} nt).all (fun r => starts r.rhs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem verified : (List.range (NT.NativeFunctionAccessor.ctorIdx+1)).all
    (fun i => valid (NT.ofNat i)) = true := by rfl

private theorem starts_rule (ok : start nt = true) (mem : r ∈ productions {} nt) :
    nt = .Identifier ∨ starts r.rhs = true := by
  have h : nt.ctorIdx < NT.NativeFunctionAccessor.ctorIdx + 1 := by
    cases nt <;> first | contradiction | decide
  have v := List.all_eq_true.mp verified _ (List.mem_range.mpr h)
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at v
  simp only [valid,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at v
  rcases v with v|v
  · exact .inl v
  · exact .inr (List.all_eq_true.mp v _ mem)

private theorem subword (eq : part ++ more = [] ∨ part ++ more = [keyword]) :
    part = [] ∨ part = [keyword] := by
  rcases eq with e|e
  · exact .inl (List.append_eq_nil_iff.mp e).1
  · cases part with
    | nil => exact .inl rfl
    | cons x xs =>
      obtain ⟨rfl,v⟩ := List.cons.inj e
      rw [(List.append_eq_nil_iff.mp v).1]
      exact .inr rfl

private theorem cannotFinish
    (d : Derivation {} (productions {}) env body ts rest)
    (ok : starts body = true) (eq : ts = part ++ rest) (small : part = [] ∨ part = [keyword]) :
    False := by
  induction d generalizing part with
  | word w next _ =>
    obtain ⟨more,tail⟩ := next.suffix
    rw [tail,←List.cons_append] at eq
    have e := List.append_cancel_right eq
    rcases small with rfl|rfl <;> cases e
    rw [←w] at ok
    simp [starts] at ok
    split at ok <;> try contradiction
    subst_vars
    cases next with
    | word _ z => cases z
  | token lex next _ _ =>
    obtain ⟨more,tail⟩ := next.suffix
    rw [tail,←List.cons_append] at eq
    have e := List.append_cancel_right eq
    rcases small with rfl|rfl <;> cases e
    exact Closed.noStart noD lex ok (t := ⟨[100],false,[]⟩) (tail := input [101,98,117,103,103,101,114]) rfl rfl
  | look _ _ ih => exact ih ok eq small
  | @call nt r env args chunk tail body rest mem _ sub check next inner _ =>
    obtain ⟨more,h⟩ := next.suffix
    rw [h,←List.append_assoc] at eq
    have front := subword (part := chunk) (more := more) (by rw [List.append_cancel_right eq];exact small)
    rcases starts_rule ok mem with rfl|good
    · change r ∈ rulesIdentifier at mem
      simp only [rulesIdentifier,List.mem_singleton] at mem
      subst r
      rcases front with rfl|rfl
      · cases sub with
        | token _ done => cases done
      · contradiction
    · exact inner good rfl front
  | _ => contradiction


private theorem semiOnly (d : Reaches {} t rest env parent [.word [59]] before role gap kind) :
    t.text.map Fin.val = [59] := by
  cases d with
  | word eq => exact eq
  | prior _ next => cases next

private theorem forbidden (d : Reaches {} t rest env parent body before role gap kind)
    (ok : starts body = true) (prior : before = [keyword]) (bad : t.text.map Fin.val ≠ [59]) :
    False := by
  induction d with
  | word | token | restricted => contradiction
  | take => contradiction
  | @prior _ a part suffix _ _ _ _ _ past next ih =>
    obtain ⟨past⟩ := past
    have small := subword (.inr prior)
    cases a with
    | word w =>
      generalize h : part ++ (suffix ++ t :: rest) = ts at past
      cases past with
      | @word _ _ _ _ _ x text finish =>
        cases finish
        have eq : part = [x] := List.append_cancel_right h
        subst part
        cases prior
        rw [←text] at ok
        simp [starts] at ok
        split at ok <;> try contradiction
        subst_vars
        exact bad (semiOnly next)
    | look =>
      generalize h : part ++ (suffix ++ t :: rest) = ts at past
      cases past with
      | look _ done =>
        cases done
        have eq : part = [] := List.append_cancel_right h
        subst part
        exact ih ok prior
    | call | token => exact cannotFinish past ok rfl small
    | _ => contradiction
  | @call nt r env args before parent role gap kind body mem _ chk sub ih =>
    rcases starts_rule ok mem with rfl|good
    · change r ∈ rulesIdentifier at mem
      simp only [rulesIdentifier,List.mem_singleton] at mem
      subst r before
      obtain ⟨⟨p⟩,_⟩ := chk
      cases p with
      | token _ done => cases done
    · exact ih good prior

theorem onlySemicolon (bad : t.text.map Fin.val ≠ [59]) :
    ¬allowed {} .Script [] [keyword] t rest := by
  rintro ⟨role,gap,kind,d⟩
  unfold atToken at d
  generalize eq : [keyword] = before at d
  cases d with
  | prior _ next => cases next
  | @call _ r _ _ _ _ _ _ _ _ mem _ _ sub =>
    change r ∈ rulesScript at mem
    simp only [rulesScript,List.mem_singleton] at mem
    subst r
    cases sub with
    | prior _ next => cases next
    | take path => exact forbidden path rfl eq.symm bad

theorem divOnly : ¬permits {} .Script [] [keyword] .RegularExpressionLiteral := by
  rintro ⟨t,role,gap,path⟩
  have h := LexicalAudit.lexicalBoundary (.inl rfl) path
  exact onlySemicolon (t := t) (fun eq => by rw [eq] at h;contradiction) ⟨_,_,_,path⟩

end Ecma262.Grammar.ASI.Examples.Debugger

module

public import Ecma262.Grammar.ASI.Examples

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Examples.Headers
open LexicalAudit ParseFailure

/- Recognize prefixes that would be required by a successful parse of
either negative example. The last real token is allowed in the test
language, as is a semicolon inserted before it, but such a semicolon
cannot have either protected role. Everything after the tested point
is unrestricted. -/
private inductive State where
  | initial | afterIf | ifOpen | ifLeft | greater | ifRight | ifClose
  | afterFor | forOpen | forInit | forSemi | forTest | hit
  deriving DecidableEq

private def Free (r : SemicolonRole) : Prop := r ≠ .emptyStatement ∧ r ≠ .forSeparator

private inductive Edge (t : Token) (r : SemicolonRole) : State → State → Prop where
  | ifWord (eq : t.text = [105,102]) : Edge t r .initial .afterIf
  | ifLP (eq : t.text = [40]) : Edge t r .afterIf .ifOpen
  | ifA (eq : t.text = [97]) : Edge t r .ifOpen .ifLeft
  | gt (eq : t.text = [62]) : Edge t r .ifLeft .greater
  | ifB (eq : t.text = [98]) : Edge t r .greater .ifRight
  | ifRP (eq : t.text = [41]) : Edge t r .ifRight .ifClose
  | elseWord (eq : t.text = [101,108,115,101]) : Edge t r .ifClose .hit
  | insertEmpty (eq : t.text = [59]) (free : Free r) : Edge t r .ifClose .hit
  | forWord (eq : t.text = [102,111,114]) : Edge t r .initial .afterFor
  | forLP (eq : t.text = [40]) : Edge t r .afterFor .forOpen
  | forA (eq : t.text = [97]) : Edge t r .forOpen .forInit
  | firstSemi (eq : t.text = [59]) : Edge t r .forInit .forSemi
  | forB (eq : t.text = [98]) : Edge t r .forSemi .forTest
  | forRP (eq : t.text = [41]) : Edge t r .forTest .hit
  | insertSeparator (eq : t.text = [59]) (free : Free r) : Edge t r .forTest .hit
  | tail : Edge t r .hit .hit

private inductive Path : Stream → List SemicolonRole → State → State → Prop where
  | nil : Path [] [] i i
  | cons (head : Edge t r i j) (tail : Path ts rs j k) : Path (t :: ts) (r :: rs) i k

private theorem splitPath (h : Path (left ++ right) (a ++ b) i k) (len : left.length = a.length) :
    ∃ j, Path left a i j ∧ Path right b j k := by
  induction left generalizing i a with
  | nil =>
    have ha : a = [] := List.length_eq_zero_iff.mp len.symm
    subst a
    exact ⟨_,.nil,h⟩
  | cons t ts ih =>
    cases a with
    | nil => contradiction
    | cons r rs =>
      cases h with
      | cons head tail =>
        obtain ⟨_,x,y⟩ := ih tail (Nat.succ.inj len)
        exact ⟨_,.cons head x,y⟩

private theorem arbitrary (len : ts.length = rs.length) : Path ts rs .hit .hit := by
  induction ts generalizing rs with
  | nil =>
    have e := List.length_eq_zero_iff.mp len.symm
    subst rs
    exact .nil
  | cons _ _ ih =>
    cases rs with
    | nil => contradiction
    | cons => exact .cons .tail (ih (Nat.succ.inj len))

/- Computed candidate state sets. Only the kernel-checked closure
property below is used to exclude derivations. -/
private def possible (nt : NT) : State → List State
  | .initial => match nt with
    | .PropertyName | .LiteralPropertyName | .FieldDefinition | .ClassElementName
    | .ModuleExportName | .AttributeKey | .ExportsList | .ExportSpecifier => [.afterIf, .afterFor]
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.initial]
    | _ => []
  | .afterIf => match nt with
    | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList
    | .ParenthesizedExpression | .ElementList | .MemberExpression | .NewExpression | .Arguments
    | .ArgumentList | .LeftHandSideExpression | .UpdateExpression | .UnaryExpression
    | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
    | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
    | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression
    | .LogicalORExpression | .CoalesceExpressionHead | .ShortCircuitExpression
    | .ConditionalExpression | .AssignmentExpression | .AssignmentElementList
    | .AssignmentElisionElement | .AssignmentElement | .DestructuringAssignmentTarget
    | .Expression | .ArrowParameters | .ConciseBody | .ExpressionBody | .AsyncConciseBody => [.ifClose]
    | .Statement | .StatementList | .StatementListItem | .ExpressionStatement | .LabelledItem
    | .ScriptBody | .ModuleBody | .ModuleItemList | .ModuleItem => [.hit]
    | .UniqueFormalParameters | .FormalParameters => [.afterIf]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.afterIf, .hit]
    | _ => []
  | .ifOpen => match nt with
    | .IdentifierReference | .BindingIdentifier | .LabelIdentifier | .Identifier
    | .PrimaryExpression | .PropertyDefinitionList | .PropertyDefinition | .PropertyName
    | .LiteralPropertyName | .MemberExpression | .NewExpression | .LeftHandSideExpression
    | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression
    | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
    | .AssignmentProperty | .AssignmentElement | .DestructuringAssignmentTarget | .BindingList
    | .LexicalBinding | .VariableDeclarationList | .VariableDeclaration | .BindingPropertyList
    | .BindingElementList | .BindingElisionElement | .BindingProperty | .BindingElement
    | .SingleNameBinding | .ForBinding | .CatchParameter | .FormalParameterList
    | .FormalParameter | .ArrowParameters | .PropertySetParameterList | .FieldDefinition
    | .ClassElementName | .AsyncArrowBindingIdentifier | .ModuleExportName | .ImportClause
    | .ImportedDefaultBinding | .ImportsList | .ImportSpecifier | .ImportedBinding
    | .AttributeKey | .ExportsList | .ExportSpecifier => [.ifLeft]
    | .ElementList | .ArgumentList | .RelationalExpression | .EqualityExpression
    | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression | .Expression
    | .ConciseBody | .ExpressionBody | .AsyncConciseBody => [.ifLeft, .ifRight]
    | .UniqueFormalParameters | .FormalParameters => [.ifOpen, .ifLeft]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.ifOpen]
    | _ => []
  | .ifLeft => match nt with
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.ifLeft]
    | _ => []
  | .greater => match nt with
    | .IdentifierReference | .BindingIdentifier | .LabelIdentifier | .Identifier
    | .PrimaryExpression | .ElementList | .PropertyDefinitionList | .PropertyDefinition
    | .PropertyName | .LiteralPropertyName | .MemberExpression | .NewExpression | .ArgumentList
    | .LeftHandSideExpression | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression | .RelationalExpression
    | .EqualityExpression | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
    | .AssignmentProperty | .AssignmentElement | .DestructuringAssignmentTarget | .Expression
    | .BindingList | .LexicalBinding | .VariableDeclarationList | .VariableDeclaration
    | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
    | .BindingElement | .SingleNameBinding | .ForBinding | .CatchParameter
    | .FormalParameterList | .FormalParameter | .ArrowParameters | .ConciseBody
    | .ExpressionBody | .PropertySetParameterList | .FieldDefinition | .ClassElementName
    | .AsyncConciseBody | .AsyncArrowBindingIdentifier | .ModuleExportName | .ImportClause
    | .ImportedDefaultBinding | .ImportsList | .ImportSpecifier | .ImportedBinding
    | .AttributeKey | .ExportsList | .ExportSpecifier => [.ifRight]
    | .UniqueFormalParameters | .FormalParameters => [.greater, .ifRight]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.greater]
    | _ => []
  | .ifRight => match nt with
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.ifRight]
    | _ => []
  | .ifClose => match nt with
    | .PropertyDefinitionList | .PropertyDefinition | .PropertyName | .LiteralPropertyName
    | .AssignmentPropertyList | .AssignmentProperty | .BindingPropertyList | .BindingProperty
    | .MethodDefinition | .ClassBody | .ClassElementList | .ClassElement | .FieldDefinition
    | .ClassElementName | .ModuleExportName | .ImportsList | .ImportSpecifier | .WithEntries
    | .AttributeKey | .ExportsList | .ExportSpecifier => [.hit]
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.ifClose]
    | _ => []
  | .afterFor => match nt with
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.afterFor]
    | _ => []
  | .forOpen => match nt with
    | .IdentifierReference | .BindingIdentifier | .LabelIdentifier | .Identifier
    | .PrimaryExpression | .ElementList | .PropertyDefinitionList | .PropertyDefinition
    | .PropertyName | .LiteralPropertyName | .MemberExpression | .NewExpression | .ArgumentList
    | .LeftHandSideExpression | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression | .RelationalExpression
    | .EqualityExpression | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
    | .AssignmentProperty | .AssignmentElement | .DestructuringAssignmentTarget | .Expression
    | .BindingList | .LexicalBinding | .VariableDeclarationList | .VariableDeclaration
    | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
    | .BindingElement | .SingleNameBinding | .ForBinding | .CatchParameter
    | .FormalParameterList | .FormalParameter | .ArrowParameters | .ConciseBody
    | .ExpressionBody | .PropertySetParameterList | .FieldDefinition | .ClassElementName
    | .AsyncConciseBody | .AsyncArrowBindingIdentifier | .ModuleExportName | .ImportClause
    | .ImportedDefaultBinding | .ImportsList | .ImportSpecifier | .ImportedBinding
    | .AttributeKey | .ExportsList | .ExportSpecifier => [.forInit]
    | .Statement | .StatementListItem | .ExpressionStatement | .LabelledItem | .ClassElement
    | .ModuleItem => [.forSemi]
    | .StatementList | .ClassBody | .ClassElementList | .ScriptBody | .ModuleBody
    | .ModuleItemList => [.forSemi, .hit]
    | .UniqueFormalParameters | .FormalParameters => [.forOpen, .forInit]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.forOpen, .forSemi, .hit]
    | _ => []
  | .forInit => match nt with
    | .Statement | .StatementListItem | .EmptyStatement | .LabelledItem | .ClassElement
    | .ModuleItem => [.forSemi]
    | .StatementList | .ClassBody | .ClassElementList | .ScriptBody | .ModuleBody
    | .ModuleItemList => [.forSemi, .hit]
    | .UniqueFormalParameters | .FormalParameters => [.forInit]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.forInit, .forSemi, .hit]
    | _ => []
  | .forSemi => match nt with
    | .IdentifierReference | .BindingIdentifier | .LabelIdentifier | .Identifier
    | .PrimaryExpression | .ElementList | .PropertyDefinitionList | .PropertyDefinition
    | .PropertyName | .LiteralPropertyName | .MemberExpression | .NewExpression | .ArgumentList
    | .LeftHandSideExpression | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression | .RelationalExpression
    | .EqualityExpression | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
    | .AssignmentProperty | .AssignmentElement | .DestructuringAssignmentTarget | .Expression
    | .BindingList | .LexicalBinding | .VariableDeclarationList | .VariableDeclaration
    | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
    | .BindingElement | .SingleNameBinding | .ForBinding | .CatchParameter
    | .FormalParameterList | .FormalParameter | .ArrowParameters | .ConciseBody
    | .ExpressionBody | .PropertySetParameterList | .FieldDefinition | .ClassElementName
    | .AsyncConciseBody | .AsyncArrowBindingIdentifier | .ModuleExportName | .ImportClause
    | .ImportedDefaultBinding | .ImportsList | .ImportSpecifier | .ImportedBinding
    | .AttributeKey | .ExportsList | .ExportSpecifier => [.forTest]
    | .Statement | .StatementList | .StatementListItem | .ExpressionStatement | .LabelledItem
    | .ClassBody | .ClassElementList | .ClassElement | .ScriptBody | .ModuleBody
    | .ModuleItemList | .ModuleItem => [.hit]
    | .UniqueFormalParameters | .FormalParameters => [.forSemi, .forTest]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.forSemi, .hit]
    | _ => []
  | .forTest => match nt with
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.forTest]
    | .ClassBody | .ClassElementList | .ClassElement => [.hit]
    | _ => []
  | .hit => [.hit]

private def guarded (nt : NT) : Bool := nt == .EmptyStatement || nt == .ForStatement

private def word (protect : Bool) (w : List Nat) : State → List State
  | .initial => if w == [105,102] then [.afterIf] else if w == [102,111,114] then [.afterFor] else []
  | .afterIf => if w == [40] then [.ifOpen] else []
  | .ifOpen => if w == [97] then [.ifLeft] else []
  | .ifLeft => if w == [62] then [.greater] else []
  | .greater => if w == [98] then [.ifRight] else []
  | .ifRight => if w == [41] then [.ifClose] else []
  | .ifClose => if w == [101,108,115,101] || (!protect && w == [59]) then [.hit] else []
  | .afterFor => if w == [40] then [.forOpen] else []
  | .forOpen => if w == [97] then [.forInit] else []
  | .forInit => if w == [59] then [.forSemi] else []
  | .forSemi => if w == [98] then [.forTest] else []
  | .forTest => if w == [41] || (!protect && w == [59]) then [.hit] else []
  | .hit => [.hit]

private def token (nt : NT) : State → List State
  | .initial => if nt == .IdentifierName then [.afterIf,.afterFor] else []
  | .ifOpen => if nt == .IdentifierName then [.ifLeft] else []
  | .greater => if nt == .IdentifierName then [.ifRight] else []
  | .ifClose => if nt == .IdentifierName then [.hit] else []
  | .forOpen => if nt == .IdentifierName then [.forInit] else []
  | .forSemi => if nt == .IdentifierName then [.forTest] else []
  | .hit => [.hit]
  | _ => []

private def atom (protect : Bool) : Atom → State → List State
  | .call nt _, i => possible nt i
  | .word w, i => word protect w i
  | .token nt _, i => token nt i
  | .opt a, i => i :: atom protect a i
  | _, i => [i]

private def run (protect : Bool) : List Atom → State → List State
  | [], i => [i]
  | a :: body, i => (atom protect a i).flatMap (run protect body)

private def reserved (nt : NT) (i : State) :=
  nt == .Identifier && (i == .initial || i == .ifClose)

private def check (i : State) (nt : NT) :=
  reserved nt i || (productions {} nt).all (fun r =>
    (run (guarded nt) r.rhs i).all (possible nt i).contains)

private def closed (i : State) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all
      (fun k => check i (NT.ofNat k))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem verified (i : State) : closed i := by cases i <;> rfl

private theorem subcall (syn : syntactic nt = true) (mem : r ∈ productions {} nt)
    (allowed : reserved nt i = false)
    (endpt : k ∈ run (guarded nt) r.rhs i) : k ∈ possible nt i := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have good := List.all_eq_true.mp (verified i) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at good
  have all := (Bool.or_eq_true_iff.mp good).resolve_left (by simp [allowed])
  have rule := List.all_eq_true.mp all _ mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp rule _ endpt)

private theorem wordEdge (edge : Edge t r i j) (eq : t.text.map Fin.val = w)
    (safe : protect = true → ¬Free r) : j ∈ word protect w i := by
  subst w
  cases edge <;> first
    | exact .head _
    | (rename_i txt free; have h := Bool.eq_false_iff.mpr (fun eq => safe eq free)
       rw [txt,h];exact .head _)
    | (rename_i txt; rw [txt]; exact .head _)


private def base := [NT.PrivateIdentifier,.RegularExpressionLiteral,.NoSubstitutionTemplate,
  .TemplateHead,.TemplateMiddle,.TemplateTail,.NullLiteral,.StringLiteral,.NumericLiteral,
  .DecimalLiteral,.DecimalIntegerLiteral,.DecimalDigit,.DecimalBigIntegerLiteral,.NonZeroDigit,
  .NonDecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
  .LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral]

private def names := NT.BooleanLiteral :: base
private def punctuation := [NT.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart] ++ names

private theorem lexical : Closed {} base 102 ∧ Closed {} names 97 ∧ Closed {} names 98 ∧
    Closed {} names 101 ∧ Closed {} names 105 ∧ Closed {} punctuation 40 ∧
    Closed {} punctuation 41 ∧ Closed {} punctuation 59 ∧ Closed {} punctuation 62 := by decide +kernel

private theorem covers (syn : syntaxAtoms (.token nt args) = true) :
    nt = .IdentifierName ∨ nt = .BooleanLiteral ∨ base.contains nt = true := by
  simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
  rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem noToken (closed : Closed {} xs p) (mem : xs.contains nt)
    (lex : Derivation {} (productions {}) env [.call nt args] (input (p :: ps)) []) : False :=
  Closed.noStart closed lex mem (t := ⟨[p],false,[]⟩) (tail := input ps) rfl rfl

private theorem alpha (closed : Closed {} names p) (syn : syntaxAtoms (.token nt args) = true)
    (lex : Derivation {} (productions {}) env [.call nt args] (input (p :: ps)) []) :
    nt = .IdentifierName := by
  rcases covers syn with h|rfl|h
  · exact h
  · exact False.elim (noToken closed rfl lex)
  · exact False.elim (noToken closed (List.contains_iff_mem.mpr
      (.tail _ (List.contains_iff_mem.mp h))) lex)

private theorem punct (closed : Closed {} punctuation p) (syn : syntaxAtoms (.token nt args) = true)
    (lex : Derivation {} (productions {}) env [.call nt args] (input (p :: ps)) []) : False := by
  apply noToken closed _ lex
  rcases covers syn with rfl|rfl|h
  · rfl
  · rfl
  · exact List.contains_iff_mem.mpr (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.contains_iff_mem.mp h))))))

private theorem isFor (syn : syntaxAtoms (.token nt args) = true)
    (lex : Derivation {} (productions {}) env [.call nt args] (input [102,111,114]) []) :
    nt = .IdentifierName := by
  rcases covers syn with h|rfl|h
  · exact h
  · generalize eq : input [102,111,114] = src at lex
    cases lex with
    | @call _ r _ _ _ _ _ _ mem _ sub _ next =>
      cases next
      change r ∈ rulesBooleanLiteral at mem
      simp only [rulesBooleanLiteral,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> rw [←eq] at sub <;>
        generalize eq' : input [102,111,114] = data at sub <;>
        cases sub with
        | chars spell next =>
          cases next
          have l := congrArg List.length spell
          have k := congrArg List.length eq'
          simp [input] at l k
          omega
  · exact False.elim (noToken lexical.1 h lex)

private theorem tokenEdge (edge : Edge t r i j) (syn : syntaxAtoms (.token nt args) = true)
    (lex : Derivation {} (productions {}) env [.call nt args] (input t.text) []) :
    j ∈ token nt i := by
  obtain ⟨_,a,b,e,eye,lp,rp,semi,gt⟩ := lexical
  cases edge with
  | ifWord eq => rw [eq] at lex; rw [alpha eye syn lex]; exact .head _
  | ifLP eq | forLP eq => rw [eq] at lex; exact False.elim (punct lp syn lex)
  | ifRP eq | forRP eq => rw [eq] at lex; exact False.elim (punct rp syn lex)
  | insertEmpty eq _ | insertSeparator eq _ | firstSemi eq =>
    rw [eq] at lex; exact False.elim (punct semi syn lex)
  | gt eq => rw [eq] at lex; exact False.elim (punct gt syn lex)
  | ifA eq | forA eq => rw [eq] at lex; rw [alpha a syn lex]; exact .head _
  | ifB eq | forB eq => rw [eq] at lex; rw [alpha b syn lex]; exact .head _
  | elseWord eq => rw [eq] at lex; rw [alpha e syn lex]; exact .head _
  | forWord eq => rw [eq] at lex; rw [isFor syn lex]; exact .tail _ (.head _)
  | tail => exact .head _


private theorem unreserved (mem : rule ∈ productions {} nt)
    (sub : Derivation {} (productions {}) env rule.rhs (part ++ tail) tail)
    (check : rule.check.holds {} (spelling part) = true)
    (path : Path part rs i j) : reserved nt i = false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  simp only [reserved,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at flag
  obtain ⟨rfl,either⟩ := flag
  change rule ∈ rulesIdentifier at mem
  simp only [rulesIdentifier,List.mem_singleton] at mem
  subst rule
  generalize h : part ++ tail = src at sub
  cases sub with
  | @token _ _ _ _ _ _ t lex next =>
    cases next
    have eq : part = [t] := List.append_cancel_right h
    subst part
    cases path with
    | cons edge _ =>
      rcases either with rfl|rfl
      · cases edge with
        | ifWord txt | forWord txt => simp only [spelling,List.flatMap_cons,List.flatMap_nil,txt] at check; contradiction
      · cases edge with
        | elseWord txt => simp only [spelling,List.flatMap_cons,List.flatMap_nil,txt] at check; contradiction
        | insertEmpty txt _ => rw [txt] at lex; exact punct lexical.2.2.2.2.2.2.2.1 rfl lex

private theorem childProtected (parent : SemicolonRole) (nt : NT) :
    guarded nt = true → ¬Free (childRole parent nt) := by
  simp only [guarded,Bool.or_eq_true,beq_iff_eq]
  rintro (rfl|rfl) <;> simp [Free,childRole]

private theorem matched (d : Derivation {} (productions {}) env body ts rest)
    (syn : body.all syntaxAtoms = true) (eq : ts = part ++ rest)
    (path : Path part (roles parent d) i k) (safe : protect = true → ¬Free parent) :
    k ∈ run protect body i := by
  induction d generalizing i k part protect parent with
  | done =>
    have empty : part = [] := List.append_cancel_right eq.symm
    subst part
    cases path
    exact .head _
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,h⟩ := next.suffix
    have same : part = x :: sub := List.append_cancel_right (eq.symm.trans (congrArg (x :: ·) h))
    subst part
    simp only [roles] at path
    cases path with
    | cons head more =>
      exact List.mem_flatMap.mpr ⟨_,wordEdge head text safe,ih (Bool.and_eq_true_iff.mp syn).2 h more safe⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,h⟩ := next.suffix
    have same : part = x :: sub := List.append_cancel_right (eq.symm.trans (congrArg (x :: ·) h))
    subst part
    simp only [roles] at path
    cases path with
    | cons head more =>
      obtain ⟨tok,rest⟩ := Bool.and_eq_true_iff.mp syn
      exact List.mem_flatMap.mpr ⟨_,tokenEdge head tok lex,ih rest h more safe⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact List.mem_flatMap.mpr ⟨_,.head _,ih (Bool.and_eq_true_iff.mp syn).2 eq path safe⟩
  | take _ ih =>
    obtain ⟨_,mem,tail⟩ := List.mem_flatMap.mp (ih syn eq path safe)
    exact List.mem_flatMap.mpr ⟨_,.tail _ mem,tail⟩
  | @call nt r env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,h⟩ := next.suffix
    have same : part = chunk ++ front :=
      List.append_cancel_right (eq.symm.trans (by rw [h,List.append_assoc]))
    subst part
    simp only [roles] at path
    have len := roles_count sub (childRole parent nt)
    rw [List.length_append] at len
    obtain ⟨j,first,second⟩ := splitPath path (Nat.add_right_cancel len.symm)
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syn
    have m := inner (Bool.and_eq_true_iff.mp (syntax_rule ok member)).1 rfl first (childProtected parent nt)
    exact List.mem_flatMap.mpr ⟨_,subcall ok member (unreserved member sub check first) m,
      later more h second safe⟩
  | char | chars => contradiction

private theorem reject (p : Parse {} .Script [] ts)
    (path : Path ts (roles .other p) .initial .hit) : False := by
  have h := matched p rfl (part := ts) (by simp) path (protect := false) (by simp)
  exact (by decide : State.hit ∉ run false [.call .Script []] .initial) h


private theorem leading (edge : ∀ r, Edge t r i j)
    (same : t.lineBefore = false) (brace : t.text ≠ [125]) (previous : afterRightParen before = false)
    (steps : Steps {} .Script [] before (t :: rest) output mask rs)
    (later : ∀ {out marks roles}, Steps {} .Script [] (before ++ [t]) rest out marks roles →
      Path out roles j .hit) : Path output rs i .hit := by
  cases steps with
  | copy _ more => exact .cons (edge _) (later more)
  | insert site _ => cases site <;> simp_all [insertSemicolon]

private theorem boundary (written : ∀ r, Edge t r i .hit)
    (insert : ∀ r, Free r → Edge semi r i .hit)
    (steps : Steps {} .Script [] before (t :: rest) output mask rs) : Path output rs i .hit := by
  cases steps with
  | copy _ more => exact .cons (written _) (arbitrary more.count.2.symm)
  | insert site more =>
    exact .cons (insert _ site.permitted)
      (.cons .tail (arbitrary more.count.2.symm))

/-- There is no parse with legal insertion steps for the incomplete
header. The statement following the right parenthesis cannot change
the result. In particular the proof is independent of a missing body. -/
theorem forRejected (kw : f.text = [102,111,114]) (lp : l.text = [40]) (a : x.text = [97])
    (sep : s.text = [59]) (b : y.text = [98]) (rp : r.text = [41])
    (h₁ : f.lineBefore = false) (h₂ : l.lineBefore = false) (h₃ : x.lineBefore = false)
    (h₄ : s.lineBefore = false) (h₅ : y.lineBefore = false)
    (parse : Parse {} .Script [] output) :
    ¬Steps {} .Script [] [] (f :: l :: x :: s :: y :: r :: rest) output marks (roles .other parse) := by
  intro steps
  apply reject parse
  apply leading (fun _ => .forWord kw) h₁ (by rw [kw];decide) rfl steps
  intro _ _ _ next
  apply leading (fun _ => .forLP lp) h₂ (by rw [lp];decide) (by simp [afterRightParen,kw]) next
  intro _ _ _ next
  apply leading (fun _ => .forA a) h₃ (by rw [a];decide) (by simp [afterRightParen,lp]) next
  intro _ _ _ next
  apply leading (fun _ => .firstSemi sep) h₄ (by rw [sep];decide) (by simp [afterRightParen,a]) next
  intro _ _ _ next
  apply leading (fun _ => .forB b) h₅ (by rw [b];decide) (by simp [afterRightParen,sep]) next
  intro _ _ _ next
  exact boundary (fun _ => .forRP rp) (fun _ => .insertSeparator rfl) next

/-- An inserted semicolon cannot supply the missing consequent of
this if statement, even if the alternative is itself well formed. -/
theorem ifRejected (kw : f.text = [105,102]) (lp : l.text = [40]) (a : x.text = [97])
    (gt : g.text = [62]) (b : y.text = [98]) (rp : r.text = [41]) (els : e.text = [101,108,115,101])
    (h₁ : f.lineBefore = false) (h₂ : l.lineBefore = false) (h₃ : x.lineBefore = false)
    (h₄ : g.lineBefore = false) (h₅ : y.lineBefore = false) (h₆ : r.lineBefore = false)
    (parse : Parse {} .Script [] output) :
    ¬Steps {} .Script [] [] (f :: l :: x :: g :: y :: r :: e :: rest) output marks (roles .other parse) := by
  intro steps
  apply reject parse
  apply leading (fun _ => .ifWord kw) h₁ (by rw [kw];decide) rfl steps
  intro _ _ _ next
  apply leading (fun _ => .ifLP lp) h₂ (by rw [lp];decide) (by simp [afterRightParen,kw]) next
  intro _ _ _ next
  apply leading (fun _ => .ifA a) h₃ (by rw [a];decide) (by simp [afterRightParen,lp]) next
  intro _ _ _ next
  apply leading (fun _ => .gt gt) h₄ (by rw [gt];decide) (by simp [afterRightParen,a]) next
  intro _ _ _ next
  apply leading (fun _ => .ifB b) h₅ (by rw [b];decide) (by simp [afterRightParen,gt]) next
  intro _ _ _ next
  apply leading (fun _ => .ifRP rp) h₆ (by rw [rp];decide) (by simp [afterRightParen,b]) next
  intro _ _ _ next
  exact boundary (fun _ => .elseWord els) (fun _ => .insertEmpty rfl) next

end Ecma262.Grammar.ASI.Examples.Headers

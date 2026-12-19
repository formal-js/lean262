module

public import Ecma262.Grammar.ASI.Examples

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Examples.Block
open LexicalAudit ParseFailure Operands

/- The two attempted continuations in the block example are
   { 1 2       and       { 1 ; 2 }
where the final token in each row is the one under examination.
Both end at hit. A transition through hit persists through the rest
of a production, since a prefix query never requires its completion. -/
private inductive State where
  | initial | opened | first | separated | second | hit
  deriving DecidableEq

private inductive Edge (t : Token) : State → State → Prop where
  | left (eq : t.text = [123]) : Edge t .initial .opened
  | one (eq : t.text = [49]) : Edge t .opened .first
  | next (eq : t.text = [50]) : Edge t .first .hit
  | separator (eq : t.text = [59]) : Edge t .first .separated
  | two (eq : t.text = [50]) : Edge t .separated .second
  | right (eq : t.text = [125]) : Edge t .second .hit

private inductive Path : Stream → State → State → Prop where
  | nil : Path [] i i
  | cons (head : Edge t i j) (tail : Path ts j k) : Path (t :: ts) i k

private theorem splitPath (h : Path (left ++ right) i k) :
    ∃ j, Path left i j ∧ Path right j k := by
  induction left generalizing i with
  | nil => exact ⟨_,.nil,h⟩
  | cons t ts ih =>
    cases h with
    | cons head tail =>
      obtain ⟨_,a,b⟩ := ih tail
      exact ⟨_,.cons head a,b⟩

/- Hints for all possible endpoints of syntactic calls. The proof
below validates these against every production in the grammar. -/
private def possible (nt : NT) : State → List State
  | .initial => match nt with
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.initial]
    | _ => []
  | .opened => match nt with
    | .PrimaryExpression | .Literal | .ElementList | .PropertyName | .LiteralPropertyName
    | .MemberExpression | .NewExpression | .ArgumentList | .LeftHandSideExpression
    | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression | .RelationalExpression
    | .EqualityExpression | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentElementList | .AssignmentElisionElement | .AssignmentElement
    | .DestructuringAssignmentTarget | .Expression | .ConciseBody | .ExpressionBody
    | .FieldDefinition | .ClassElementName | .AsyncConciseBody => [.first]
    | .Statement | .StatementList | .StatementListItem | .ExpressionStatement | .LabelledItem
    | .ClassBody | .ClassElementList | .ClassElement | .ScriptBody | .ModuleBody
    | .ModuleItemList | .ModuleItem => [.separated]
    | .UniqueFormalParameters | .FormalParameters => [.opened]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.opened, .separated]
    | _ => []
  | .first => match nt with
    | .PrimaryExpression | .Literal | .ElementList | .PropertyDefinitionList
    | .PropertyDefinition | .PropertyName | .LiteralPropertyName | .MemberExpression
    | .NewExpression | .CallExpression | .ArgumentList | .OptionalExpression
    | .LeftHandSideExpression | .CallMemberExpression | .UpdateExpression | .UnaryExpression
    | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
    | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
    | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression
    | .LogicalORExpression | .CoalesceExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
    | .AssignmentProperty | .AssignmentElement | .DestructuringAssignmentTarget | .Expression
    | .BindingPropertyList | .BindingProperty | .ExpressionStatement | .ConciseBody
    | .ExpressionBody | .MethodDefinition | .FieldDefinition | .ClassElementName
    | .AsyncArrowFunction | .AsyncConciseBody | .CoverCallExpressionAndAsyncArrowHead => [.hit]
    | .Statement | .StatementList | .StatementListItem | .LabelledItem | .ClassBody
    | .ClassElementList | .ClassElement | .ScriptBody | .ModuleBody | .ModuleItemList
    | .ModuleItem => [.separated, .hit]
    | .EmptyStatement => [.separated]
    | .UniqueFormalParameters | .FormalParameters => [.first]
    | .FunctionBody | .FunctionStatementList | .GeneratorBody | .AsyncGeneratorBody
    | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
    | .Module => [.first, .separated, .hit]
    | _ => []
  | .separated => match nt with
    | .PrimaryExpression | .Literal | .ElementList | .PropertyName | .LiteralPropertyName
    | .MemberExpression | .NewExpression | .ArgumentList | .LeftHandSideExpression
    | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
    | .MultiplicativeExpression | .AdditiveExpression | .ShiftExpression | .RelationalExpression
    | .EqualityExpression | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
    | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpressionHead
    | .ShortCircuitExpression | .ConditionalExpression | .AssignmentExpression
    | .AssignmentElementList | .AssignmentElisionElement | .AssignmentElement
    | .DestructuringAssignmentTarget | .Expression | .ConciseBody | .ExpressionBody
    | .FieldDefinition | .ClassElementName | .AsyncConciseBody => [.second]
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.separated]
    | _ => []
  | .second => match nt with
    | .TemplateSpans | .TemplateMiddleList => [.hit]
    | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
    | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
    | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => [.second]
    | _ => []
  | .hit => [.hit]

private def basic := [NT.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,
  .PrivateIdentifier,.RegularExpressionLiteral,.NoSubstitutionTemplate,.TemplateHead,
  .NullLiteral,.BooleanLiteral,.StringLiteral]

private def digit := [NT.TemplateMiddle,.TemplateTail] ++ basic

private def closing := [NT.NumericLiteral,.DecimalLiteral,.DecimalIntegerLiteral,
  .DecimalDigit,.DecimalBigIntegerLiteral,.NonZeroDigit,.NonDecimalIntegerLiteral,.BinaryIntegerLiteral,
  .OctalIntegerLiteral,.HexIntegerLiteral,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral] ++ basic

private def other := [NT.TemplateMiddle,.TemplateTail] ++ closing

private theorem lexical : Closed {} other 123 ∧ Closed {} digit 49 ∧ Closed {} digit 50 ∧
    Closed {} other 59 ∧ Closed {} closing 125 := by decide +kernel

private def word (w : List Nat) : State → List State
  | .initial => if w == [123] then [.opened] else []
  | .opened => if w == [49] then [.first] else []
  | .first => if w == [50] then [.hit] else if w == [59] then [.separated] else []
  | .separated => if w == [50] then [.second] else []
  | .second => if w == [125] then [.hit] else []
  | .hit => [.hit]

private def token (nt : NT) : State → List State
  | .initial => if other.contains nt then [] else [.opened]
  | .opened => if digit.contains nt then [] else [.first]
  | .first => (if digit.contains nt then [] else [.hit]) ++
              (if other.contains nt then [] else [.separated])
  | .separated => if digit.contains nt then [] else [.second]
  | .second => if closing.contains nt then [] else [.hit]
  | .hit => [.hit]

private def atom : Atom → State → List State
  | .call nt _, i => possible nt i
  | .word w, i => word w i
  | .token nt _, i => token nt i
  | .opt a, i => i :: atom a i
  | _, i => [i]

private def run : List Atom → State → List State
  | [], i => [i]
  | a :: body, i => (atom a i).flatMap (run body)

private theorem hit (body : List Atom) : State.hit ∈ run body .hit := by
  induction body with
  | nil => exact .head _
  | cons a _ ih =>
    exact List.mem_flatMap.mpr ⟨.hit,by cases a <;> exact .head _,ih⟩

private def check (i : State) (nt : NT) :=
  (productions {} nt).all (fun rule => (run rule.rhs i).all (possible nt i).contains)

private def closed (i : State) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all
      (fun k => check i (NT.ofNat k))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem verified (i : State) : closed i := by cases i <;> rfl

private theorem subcall (syn : syntactic nt = true) (mem : r ∈ productions {} nt)
    (endpt : k ∈ run r.rhs i) : k ∈ possible nt i := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have good := List.all_eq_true.mp (verified i) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at good
  have rule := List.all_eq_true.mp good _ mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp rule _ endpt)

private theorem noToken {set : List NT} (closed : Closed {} set p)
    (lex : Derivation {} (productions {}) env [.call nt args] (input [p]) []) :
    set.contains nt = false := by
  exact Bool.eq_false_iff.mpr fun h =>
    Closed.noStart closed lex h (t := ⟨[p],false,[]⟩) (tail := []) rfl rfl

private theorem tokenEdge (edge : Edge t i j)
    (lex : Derivation {} (productions {}) env [.call nt args] (input t.text) []) :
    j ∈ token nt i := by
  obtain ⟨openBrace,one,two,semi,closeBrace⟩ := lexical
  cases edge with
  | left eq => rw [eq] at lex; simp only [token,noToken openBrace lex] <;> simp
  | one eq => rw [eq] at lex; simp only [token,noToken one lex] <;> simp
  | next eq => rw [eq] at lex; simp only [token,noToken two lex] <;> simp
  | separator eq => rw [eq] at lex; simp only [token,noToken semi lex] <;> simp
  | two eq => rw [eq] at lex; simp only [token,noToken two lex] <;> simp
  | right eq => rw [eq] at lex; simp only [token,noToken closeBrace lex] <;> simp

private theorem wordEdge (edge : Edge t i j) (eq : t.text.map Fin.val = w) :
    j ∈ word w i := by
  subst w
  cases edge <;> rename_i txt <;> rw [txt] <;> exact .head _


private theorem single (h : j ∈ run [a] i) : j ∈ atom a i := by
  simpa [run] using h

private theorem matched (d : Derivation {} (productions {}) env body ts rest)
    (syn : body.all syntaxAtoms = true) (eq : ts = part ++ rest) (path : Path part i k) :
    k ∈ run body i := by
  induction d generalizing i k part with
  | done =>
    have empty : part = [] := List.append_cancel_right eq.symm
    subst part
    cases path
    exact .head _
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,h⟩ := next.suffix
    have same : part = x :: sub := List.append_cancel_right (eq.symm.trans (congrArg (x :: ·) h))
    subst part
    cases path with
    | cons edge more =>
      exact List.mem_flatMap.mpr ⟨_,wordEdge edge text,ih (Bool.and_eq_true_iff.mp syn).2 h more⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,h⟩ := next.suffix
    have same : part = x :: sub := List.append_cancel_right (eq.symm.trans (congrArg (x :: ·) h))
    subst part
    cases path with
    | cons edge more =>
      exact List.mem_flatMap.mpr ⟨_,tokenEdge edge lex,ih (Bool.and_eq_true_iff.mp syn).2 h more⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact List.mem_flatMap.mpr ⟨_,.head _,ih (Bool.and_eq_true_iff.mp syn).2 eq path⟩
  | take _ ih =>
    obtain ⟨_,mem,tail⟩ := List.mem_flatMap.mp (ih syn eq path)
    exact List.mem_flatMap.mpr ⟨_,.tail _ mem,tail⟩
  | @call nt r env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,h⟩ := next.suffix
    have same : part = chunk ++ front :=
      List.append_cancel_right (eq.symm.trans (by rw [h,List.append_assoc]))
    subst part
    obtain ⟨j,first,second⟩ := splitPath path
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syn
    have m := inner (Bool.and_eq_true_iff.mp (syntax_rule ok member)).1 rfl first
    exact List.mem_flatMap.mpr ⟨_,subcall ok member m,later more h second⟩
  | char | chars => contradiction

private theorem reached (d : Reaches {} t rest env parent body before role gap kind)
    (syn : body.all syntaxAtoms = true) (path : Path (before ++ [t]) i .hit) :
    State.hit ∈ run body i := by
  induction d generalizing i with
  | word text =>
    cases path with
    | cons head tail => cases tail; exact List.mem_flatMap.mpr ⟨_,wordEdge head text,hit _⟩
  | token lex =>
    obtain ⟨lex⟩ := lex
    cases path with
    | cons head tail => cases tail; exact List.mem_flatMap.mpr ⟨_,tokenEdge head lex,hit _⟩
  | prior past _ ih =>
    rw [List.append_assoc] at path
    obtain ⟨_,front,more⟩ := splitPath path
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp syn
    obtain ⟨past⟩ := past
    have done := matched past (by simpa using first) rfl front
    exact List.mem_flatMap.mpr ⟨_,single done,ih rest more⟩
  | take _ ih =>
    have ok := (Bool.and_eq_true_iff.mp syn).1
    have x := single (ih (by simpa [syntaxAtoms] using ok) path)
    exact List.mem_flatMap.mpr ⟨_,.tail _ x,hit _⟩
  | call mem _ _ _ ih =>
    have ok := (Bool.and_eq_true_iff.mp syn).1
    have x := ih (Bool.and_eq_true_iff.mp (syntax_rule ok mem)).1 path
    exact List.mem_flatMap.mpr ⟨_,subcall ok mem x,hit _⟩
  | restricted _ ih =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syn).2).1
    have x := single (ih (by simpa using ok) path)
    exact List.mem_flatMap.mpr ⟨_,.head _,List.mem_flatMap.mpr ⟨_,x,hit _⟩⟩

/-- In the draft block example, 2 is not an allowed continuation after
the first expression, regardless of preceding trivia or following input. -/
theorem secondOffends (lb : l.text = [123]) (one : a.text = [49]) (two : b.text = [50]) :
    ¬allowed {} .Script [] [l,a] b rest := by
  rintro ⟨_,_,_,d⟩
  have h := reached d rfl (.cons (.left lb) (.cons (.one one) (.cons (.next two) .nil)))
  exact (by decide : State.hit ∉ run [.call .Script []] .initial) h

/-- Even after inserting the first semicolon, the closing brace cannot
follow the bare expression 2 before its own semicolon is supplied. -/
theorem braceOffends (lb : l.text = [123]) (one : a.text = [49])
    (two : b.text = [50]) (rb : r.text = [125]) :
    ¬allowed {} .Script [] [l,a,semi,b] r rest := by
  rintro ⟨_,_,_,d⟩
  have h := reached d rfl (.cons (.left lb) (.cons (.one one)
    (.cons (.separator rfl) (.cons (.two two) (.cons (.right rb) .nil)))))
  exact (by decide : State.hit ∉ run [.call .Script []] .initial) h


private theorem sameLine (same : t.lineBefore = false) (brace : t.text ≠ [125])
    (previous : afterRightParen before = false) :
    ¬BeforeToken c goal args before t rest role := by
  intro h
  cases h <;> simp_all [insertSemicolon]

/-- No choice of inserted semicolons can repair the first three tokens
of the one-line version, whatever the rest of the input. -/
theorem rejected (lb : l.text = [123]) (one : a.text = [49]) (two : b.text = [50])
    (s₁ : l.lineBefore = false) (s₂ : a.lineBefore = false) (s₃ : b.lineBefore = false)
    (parse : Parse {} .Script [] output) :
    ¬Steps {} .Script [] [] (l :: a :: b :: rest) output mask rs := by
  intro steps
  cases steps with
  | insert site _ => exact sameLine s₁ (by rw [lb];decide) rfl site
  | copy _ next =>
    cases next with
    | insert site _ =>
      exact sameLine s₂ (by rw [one];decide) (by simp [afterRightParen,lb]) site
    | copy _ next =>
      cases next with
      | insert site _ =>
        exact sameLine s₃ (by rw [two];decide) (by simp [afterRightParen,one]) site
      | copy _ next =>
        exact secondOffends lb one two (allowedOfParse rfl parse)

end Ecma262.Grammar.ASI.Examples.Block

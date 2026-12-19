module

public import Ecma262.Runtime.SourceAgreement.Localization.Declaration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites
open Grammar Layouts Categories

def exportWord := [101,120,112,111,114,116]
def importWord := [105,109,112,111,114,116]

/-- The initial calls reachable from StatementListItem. The closure check
below includes the conditional grammar additions and empty choices. -/
private def initial : List NT := [
  .IdentifierReference, .BindingIdentifier, .LabelIdentifier, .Identifier, .PrimaryExpression,
  .CoverParenthesizedExpressionAndArrowParameterList, .Literal, .ArrayLiteral, .ObjectLiteral,
  .TemplateLiteral, .SubstitutionTemplate, .MemberExpression, .SuperProperty, .MetaProperty,
  .NewTarget, .ImportMeta, .NewExpression, .CallExpression, .SuperCall, .ImportCall,
  .OptionalExpression, .LeftHandSideExpression, .UpdateExpression, .UnaryExpression,
  .CoverAwaitExpressionAndAwaitUsingDeclarationHead, .ExponentiationExpression,
  .MultiplicativeExpression, .AdditiveExpression, .ShiftExpression, .RelationalExpression,
  .EqualityExpression, .BitwiseANDExpression, .BitwiseXORExpression, .BitwiseORExpression,
  .LogicalANDExpression, .LogicalORExpression, .CoalesceExpression, .CoalesceExpressionHead,
  .ShortCircuitExpression, .ConditionalExpression, .AssignmentExpression, .Expression, .Statement,
  .Declaration, .HoistableDeclaration, .BreakableStatement, .BlockStatement, .Block,
  .StatementListItem, .LexicalDeclaration, .LetOrConst, .UsingDeclaration, .AwaitUsingDeclaration,
  .VariableStatement, .EmptyStatement, .ExpressionStatement, .IfStatement, .IterationStatement,
  .DoWhileStatement, .WhileStatement, .ForStatement, .ForInOfStatement, .ContinueStatement,
  .BreakStatement, .ReturnStatement, .WithStatement, .SwitchStatement, .LabelledStatement,
  .ThrowStatement, .TryStatement, .DebuggerStatement, .FunctionDeclaration, .FunctionExpression,
  .ArrowFunction, .ArrowParameters, .GeneratorDeclaration, .GeneratorExpression, .YieldExpression,
  .AsyncGeneratorDeclaration, .AsyncGeneratorExpression, .ClassDeclaration, .ClassExpression,
  .AsyncFunctionDeclaration, .AsyncFunctionExpression, .AsyncArrowFunction,
  .CoverCallExpressionAndAsyncArrowHead]

private def disjoint (k : Categories.Kind) := decide (k ≠ kind importWord ∧ k ≠ kind exportWord)

private def expression : List Atom → Bool
  | .word w :: _ => decide (w = [40] ∨ w = [46])
  | _ => false

private def allows : List Atom → Bool
  | .call n _ :: _ => initial.contains n
  | .word w :: more => decide (w ≠ exportWord) && (if w = importWord then expression more else true)
  | .token n _ :: _ => (possibilities n).all disjoint
  | _ => false

set_option smartUnfolding false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem checked (c : Config) :
    initial.all (fun nt => nt == .Identifier || (rows c nt).all allows) = true := by
  cases c with
  | mk a _ s _ _ _ =>
    cases a
    · rfl
    cases s <;> rfl

def StatementStart (ts : Stream) :=
  ∃ t more, ts = t :: more ∧ t.text.map Fin.val ≠ exportWord ∧
    (t.text.map Fin.val = importWord →
      ∃ u tail, more = u :: tail ∧ (u.text.map Fin.val = [40] ∨ u.text.map Fin.val = [46]))

theorem StatementStart.append (p : StatementStart ts) (suffix : Stream) :
    StatementStart (ts ++ suffix) := by
  obtain ⟨t,more,rfl,ne,h⟩ := p
  refine ⟨t,more ++ suffix,rfl,ne,fun eq => ?_⟩
  obtain ⟨u,tail,rfl,tag⟩ := h eq
  exact ⟨u,tail ++ suffix,rfl,tag⟩

private theorem ordinary (t : Token) (s : Stream) (yes : disjoint (kind (t.text.map Fin.val))) :
    StatementStart (t :: s) := by
  obtain ⟨ni,ne⟩ := of_decide_eq_true yes
  exact ⟨t,s,rfl,fun e => ne (congrArg kind e),fun e => (ni (congrArg kind e)).elim⟩

private theorem begins (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (first : nt ∈ initial) : StatementStart ts := by
  have ok := List.all_eq_true.mp (checked c) _ first
  rcases Bool.or_eq_true_iff.mp ok with id|valid
  · obtain rfl := beq_iff_eq.mp id
    obtain ⟨t,rfl,k⟩ := identifier p
    exact ordinary t [] (by rw [k];rfl)
  obtain ⟨_,mem,f⟩ := layout syn p
  have permitted := List.all_eq_true.mp valid _ mem
  rw [←p.span]
  cases f with
  | done => contradiction
  | word t more =>
    rw [allows] at permitted
    obtain ⟨no,after⟩ := Bool.and_eq_true_iff.mp permitted
    refine ⟨t,_,rfl,of_decide_eq_true no,fun eq => ?_⟩
    rw [ite_eq_left eq] at after
    cases more with
    | word u tail => exact ⟨u,_,rfl,of_decide_eq_true after⟩
    | _ => contradiction
  | @token _ _ child _ t _ _ =>
    cases (p.children syn).head with
    | token cat parsed =>
      exact ordinary t _ (List.all_eq_true.mp permitted _ (member cat parsed))
  | @call child _ part _ _ _ _ inside lic _ =>
    exact (begins lic inside (List.contains_iff_mem.mp permitted)).append _
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

/-- A statement cannot start with export. A leading import must be the
start of an import call or import.meta, even under recursive expressions. -/
theorem statementStart (p : Licensed c .StatementListItem env ts rest xs) :
    StatementStart ts := begins p rfl (by unfold initial;decide)

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites

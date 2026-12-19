module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Semis

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads
open Grammar Layouts Categories Chains

def funWord := [102,117,110,99,116,105,111,110]
def classWord := [99,108,97,115,115]

def role : Categories.Kind → NT
  | .exact [123] => .BlockStatement
  | .exact [118,97,114] => .VariableStatement
  | .exact [59] => .EmptyStatement
  | .exact [105,102] => .IfStatement
  | .exact [100,111] | .exact [119,104,105,108,101]
  | .exact [102,111,114] | .exact [115,119,105,116,99,104] => .BreakableStatement
  | .exact [99,111,110,116,105,110,117,101] => .ContinueStatement
  | .exact [98,114,101,97,107] => .BreakStatement
  | .exact [114,101,116,117,114,110] => .ReturnStatement
  | .exact [119,105,116,104] => .WithStatement
  | .exact [116,104,114,111,119] => .ThrowStatement
  | .exact [116,114,121] => .TryStatement
  | .exact [100,101,98,117,103,103,101,114] => .DebuggerStatement
  | .exact [102,117,110,99,116,105,111,110] => .HoistableDeclaration
  | .exact [99,108,97,115,115] => .ClassDeclaration
  | .exact [102,105,110,97,108,108,121] => .Finally
  | .exact [58] => .LabelledStatement
  | _ => .ExpressionStatement

def statements := [NT.BlockStatement,.VariableStatement,.EmptyStatement,.ExpressionStatement,
   .IfStatement,.BreakableStatement,.ContinueStatement,.BreakStatement,.ReturnStatement,
   .WithStatement,.LabelledStatement,.ThrowStatement,.TryStatement,.DebuggerStatement]

def tracked := Operators.audience ++ [
  .StatementListItem,.ModuleItem,.Declaration,.Statement,.ExportDeclaration,.ImportDeclaration,
  .ClassDeclaration,.HoistableDeclaration,.LexicalDeclaration,.AsyncFunctionDeclaration,
  .AsyncGeneratorDeclaration,.FunctionDeclaration,.GeneratorDeclaration,.AwaitUsingDeclaration,
  .LetOrConst,.UsingDeclaration,.Block,.IterationStatement,.SwitchStatement,.Expression,
  .ArrowFunction,.AsyncArrowFunction,.ConditionalExpression,.YieldExpression,.ArrowParameters,
  .AssignmentExpression,.DoWhileStatement,.ForInOfStatement,.ForStatement,.WhileStatement,
  .BindingList,.LexicalBinding,.BindingPattern,.ObjectBindingPattern,.ArrayBindingPattern,
  .LabelIdentifier] ++ statements

def options (nt : NT) : List NT :=
  match nt with
  | .StatementListItem | .Statement | .ModuleItem =>
    .HoistableDeclaration :: .ClassDeclaration :: statements
  | .Declaration | .HoistableDeclaration => [.HoistableDeclaration,.ClassDeclaration,.ExpressionStatement]
  | .AsyncFunctionDeclaration | .AsyncGeneratorDeclaration
  | .LabelIdentifier | .LabelledStatement | .LexicalDeclaration | .BindingIdentifier | .Identifier
  | .LetOrConst | .UsingDeclaration | .AwaitUsingDeclaration
  | .CoverAwaitExpressionAndAwaitUsingDeclarationHead => [.ExpressionStatement]
  | .Block => [.BlockStatement]
  | .IterationStatement | .SwitchStatement | .DoWhileStatement | .WhileStatement
  | .ForStatement | .ForInOfStatement => [.BreakableStatement]
  | .ClassDeclaration => [.ClassDeclaration]
  | .FunctionDeclaration | .GeneratorDeclaration => [.HoistableDeclaration]
  | _ => if nt != .ExpressionStatement && statements.contains nt then [nt]
         else [.BlockStatement,.HoistableDeclaration,.ClassDeclaration,.ExpressionStatement]

def valid (nt : NT) : List Atom → Bool
  | .word word :: _ => (options nt).contains (role (kind word))
  | .token child _ :: _ => (possibilities child).all fun k => (options nt).contains (role k)
  | .call child _ :: _ => tracked.contains child && (options child).all (options nt).contains
  | _ => false

def checks (c : Config) (nt : NT) :=
  LexicalAudit.syntactic nt && !(options nt).contains .Finally &&
    (nt == .Identifier || (rows c nt).all (valid nt))

set_option smartUnfolding false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem verified (c : Config) : tracked.all (checks c) := by
  cases c with
  | mk a _ s _ _ _ =>
    cases a
    · rfl
    cases s <;> rfl

def start (t : Token) := role (kind (spellingOf t))

theorem lead (p : Licensed c nt env ts rest xs) (mem : nt ∈ tracked) :
    ∃ t tail, ts = t :: tail ∧ start t ∈ options nt := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (verified c) nt mem)
  have syn := (Bool.and_eq_true_iff.mp a).1
  rcases Bool.or_eq_true_iff.mp b with id|rows
  · cases beq_iff_eq.mp id
    obtain ⟨t,rfl,k⟩ := identifier p
    refine ⟨_,_,rfl,?_⟩
    rw [start,spellingOf,k]
    exact .head _
  obtain ⟨_,m,f⟩ := layout syn p
  have ok := List.all_eq_true.mp rows _ m
  rw [←p.span]
  cases f with
  | done => contradiction
  | word => exact ⟨_,_,rfl,List.contains_iff_mem.mp ok⟩
  | token =>
    cases (p.children syn).head with
    | token cat parsed => exact ⟨_,_,rfl,List.contains_iff_mem.mp
        (List.all_eq_true.mp ok _ (Categories.member cat parsed))⟩
  | call _ lic _ =>
    obtain ⟨child,sub⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,_,rfl,k⟩ := lead lic (List.contains_iff_mem.mp child)
    exact ⟨_,_,rfl,List.contains_iff_mem.mp (List.all_eq_true.mp sub _ k)⟩
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega

theorem avoids (m : nt ∈ tracked) : ItemStart nt := by
  intro c _ _ _ _ p t tail eq name
  obtain ⟨u,_,rfl,k⟩ := lead p m
  cases eq
  rw [start,spellingOf,name] at k
  have no := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (verified c) _ m)).1).2
  exact Bool.false_ne_true ((Bool.not_eq_true' _).mp no |>.symm.trans (List.contains_iff_mem.mpr k))

theorem itemStart : ItemStart .StatementListItem := avoids (by decide)
theorem moduleStart : ItemStart .ModuleItem := avoids (by decide)

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Heads

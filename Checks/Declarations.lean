import Ecma262.Grammar.Declarations
import Checks.ModuleSyntax

namespace Checks.Declarations
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem vars_from_decls (tree : Node) :
    varDeclaredNames tree =
      (do Declarations.namesOf (← varScopedDeclarations tree)) := by
  unfold varDeclaredNames varScopedDeclarations
  cases Grammar.Declarations.scopes tree <;> rfl

theorem top_vars_from_decls (tree : Node) :
    topLevelVarDeclaredNames tree =
      (do Declarations.namesOf (← topLevelVarScopedDeclarations tree)) := by
  unfold topLevelVarDeclaredNames topLevelVarScopedDeclarations
  cases Grammar.Declarations.scopes tree <;> rfl

theorem using_constant (tree : Node) (usingDecl : isUsingDeclaration tree = .ok true) :
    isConstantDeclaration tree = .ok true ∧ isAwaitUsingDeclaration tree = .ok false := by
  unfold isConstantDeclaration isUsingDeclaration isAwaitUsingDeclaration at *
  cases h : Grammar.Declarations.declarationKind tree <;> rw [h] at usingDecl
  case error => cases usingDecl
  case ok k => cases k <;> first | exact ⟨rfl,rfl⟩ | cases usingDecl

theorem await_using_constant (tree : Node) (usingDecl : isAwaitUsingDeclaration tree = .ok true) :
    isConstantDeclaration tree = .ok true ∧ isUsingDeclaration tree = .ok false := by
  unfold isConstantDeclaration isUsingDeclaration isAwaitUsingDeclaration at *
  cases h : Grammar.Declarations.declarationKind tree <;> rw [h] at usingDecl
  case error => cases usingDecl
  case ok k => cases k <;> first | exact ⟨rfl,rfl⟩ | cases usingDecl

theorem imported_names :
    lexicallyDeclaredNames (root ModuleSyntax.imports) = .ok [ModuleSyntax.x] ∧
    lexicallyScopedDeclarations (root ModuleSyntax.imports) = .ok [] ∧
    varScopedDeclarations (root ModuleSyntax.imports) = .ok [] := ⟨rfl,rfl,rfl⟩

theorem default_agrees :
    boundNames (root ModuleSyntax.namedClass) = exportBoundNames (root ModuleSyntax.namedClass) ∧
    boundNames (root ModuleSyntax.namedClass) = .ok [ModuleSyntax.x,syntheticDefault] ∧
    (lexicallyScopedDeclarations (root ModuleSyntax.namedClass)).map (List.map Node.symbol) =
      .ok [some .ClassDeclaration] := ⟨rfl,rfl,rfl⟩

def yieldTok : Token := ⟨[121,105,101,108,100],false,[32]⟩
def awaitTok : Token := ⟨[97,119,97,105,116],false,[32]⟩
def useTok : Token := ⟨[117,115,105,110,103],false,[32]⟩
def fn : Token := ⟨[102,117,110,99,116,105,111,110],false,[]⟩
def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def lb : Token := ⟨[123],false,[]⟩
def rb : Token := ⟨[125],false,[]⟩
def letTok : Token := ⟨[108,101,116],false,[]⟩
def semi : Token := ⟨[59],false,[]⟩
def y : JSString := ⟨[121,105,101,108,100],by decide⟩
def a : JSString := ⟨[97,119,97,105,116],by decide⟩
def off : Env := fun _ => false
def defTokens := [fn,yieldTok,lp,rp,lb,rb]

def functionList : Parse {} .StatementList [] defTokens := by
  refine Derivation.call (part := defTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := defTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := defTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := defTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := defTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := fn) rfl ?_) rfl .done
  refine Derivation.call (part := [yieldTok]) (ts := [lp,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := yieldTok) rfl .done) rfl (.word (t := lp) rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

theorem function_boundary :
    lexicallyDeclaredNames (root functionList) = .ok [y] ∧
    varDeclaredNames (root functionList) = .ok [] ∧
    topLevelLexicallyDeclaredNames (root functionList) = .ok [] ∧
    topLevelVarDeclaredNames (root functionList) = .ok [y] ∧
    topLevelVarScopedDeclarations (root functionList) =
      lexicallyScopedDeclarations (root functionList) := ⟨rfl,rfl,rfl,rfl,rfl⟩

def letTokens := [letTok,awaitTok,semi]
def lexicalList : Parse {} .StatementList [] letTokens := by
  refine Derivation.call (part := letTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := letTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := letTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := letTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [letTok]) (ts := [awaitTok,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := letTok) rfl .done) rfl ?_
  refine Derivation.call (part := [awaitTok]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := [awaitTok]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [awaitTok]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := awaitTok) rfl .done) rfl (.skip .done)

theorem lexical_wrapper :
    topLevelLexicallyDeclaredNames (root lexicalList) = .ok [a] ∧
    (topLevelLexicallyScopedDeclarations (root lexicalList)).map (List.map Node.symbol) =
      .ok [some .Declaration] ∧
    (lexicallyScopedDeclarations (root lexicalList)).map (List.map Node.symbol) =
      .ok [some .LexicalDeclaration] := ⟨rfl,rfl,rfl⟩

def awaitUsingHead : Parse {} .ForDeclaration [.on .Using,.on .Await] [awaitTok,useTok,yieldTok] := by
  refine Derivation.call (part := [awaitTok,useTok,yieldTok]) (ts := [])
    (r := ⟨[(.Using,true),(.Await,true)],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp; grind [bindArgs])
    (.word (t := awaitTok) rfl (.noLT rfl (.word (t := useTok) rfl (.noLT rfl ?_)))) rfl .done
  refine Derivation.call (part := [yieldTok]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [yieldTok]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := yieldTok) rfl .done) rfl .done

theorem await_using_head :
    boundNames (root awaitUsingHead) = .ok [y] ∧
    isUsingDeclaration (root awaitUsingHead) = .ok false ∧
    isAwaitUsingDeclaration (root awaitUsingHead) = .ok true := ⟨rfl,rfl,rfl⟩

def ellipsis : Token := ⟨[46,46,46],false,[]⟩
def comma : Token := ⟨[44],false,[]⟩
def args := [lp,ellipsis,yieldTok,rp]

def covered : Parse {} .ArrowParameters [] args := by
  refine Derivation.call (part := args) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := args) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.word (t := lp) rfl (.word (t := ellipsis) rfl ?_)) rfl .done
  exact Derivation.call (part := [yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := yieldTok) rfl .done) rfl (.word (t := rp) rfl .done)

def supplemental : Parse {} .ArrowFormalParameters (arrowArgs off) args := by
  refine Derivation.call (part := args) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := [ellipsis,yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := [ellipsis,yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ellipsis,yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ellipsis,yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := ellipsis) rfl ?_) rfl .done
  exact Derivation.call (part := [yieldTok]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := yieldTok) rfl .done) rfl .done

theorem arrow_requires_cover :
    (boundNames (root covered)).toOption = none ∧ BoundNames {} (root covered) [y] := by
  refine ⟨rfl,?_⟩
  exact .arrow _ rfl supplemental rfl

def objectTokens := [lb,yieldTok,comma,ellipsis,awaitTok,rb]
def pattern : Parse {} .ObjectBindingPattern [] objectTokens := by
  refine Derivation.call (part := objectTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) (.word (t := lb) rfl ?_) rfl .done
  refine Derivation.call (part := [yieldTok]) (ts := [comma,ellipsis,awaitTok,rb])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word (t := comma) rfl ?_)
  · refine Derivation.call (part := [yieldTok]) (ts := [comma,ellipsis,awaitTok,rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [yieldTok]) (ts := [comma,ellipsis,awaitTok,rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := [yieldTok]) (ts := [comma,ellipsis,awaitTok,rb])
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := yieldTok) rfl .done)
      rfl (.skip .done)
  · refine Derivation.call (part := [ellipsis,awaitTok]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := ellipsis) rfl ?_) rfl (.word (t := rb) rfl .done)
    exact Derivation.call (part := [awaitTok]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) (.word (t := awaitTok) rfl .done) rfl .done

theorem rest_after_property : boundNames (root pattern) = .ok [y,a] := by rfl

def join (nt : NT) (nodes : List Node) : Node :=
  .production nt (nodes.flatMap Node.span) off nodes

def word (ps : List CodePoint) : Node := .terminal [⟨ps,false,[]⟩]
def bind (t : Token) := join .BindingIdentifier [.terminal [t]]
def varDecl (t : Token) := join .VariableDeclaration [bind t]
def varStmt (t : Token) := join .Statement [join .VariableStatement
  [word [118,97,114],join .VariableDeclarationList [varDecl t],.terminal [semi]]]
def block (s : Node) := join .Block [.terminal [lb],s,.terminal [rb]]
def stmtList (s : Node) := join .StatementList [join .StatementListItem [s]]
def varBlock (t : Token) := block (stmtList (varStmt t))

theorem nested_block_stops_lexicals :
    let list := stmtList (join .Statement [join .BlockStatement [block (root lexicalList)]])
    lexicallyDeclaredNames list = .ok [] ∧ varDeclaredNames list = .ok [] := ⟨rfl,rfl⟩

theorem body_scopes :
    let body := join .FunctionBody [join .FunctionStatementList [root functionList]]
    let staticBody := join .ClassStaticBlockBody [join .ClassStaticBlockStatementList [root functionList]]
    varDeclaredNames (join .GeneratorBody [body]) = .ok [y] ∧
    varDeclaredNames (join .AsyncGeneratorBody [body]) = .ok [y] ∧
    lexicallyDeclaredNames (join .AsyncGeneratorBody [body]) = .ok [] ∧
    varDeclaredNames staticBody = .ok [y] ∧
    lexicallyDeclaredNames staticBody = .ok [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem var_order_catch_parameter_excluded (param : Node) :
    let handler := join .Catch [word [99,97,116,99,104],.terminal [lp],join .CatchParameter [param],
      .terminal [rp],varBlock awaitTok]
    let last := join .Finally [word [102,105,110,97,108,108,121],varBlock yieldTok]
    let tree := join .TryStatement [word [116,114,121],varBlock yieldTok,handler,last]
    varDeclaredNames tree = .ok [y,a,y] ∧
    varScopedDeclarations tree = .ok [varDecl yieldTok,varDecl awaitTok,varDecl yieldTok] :=
  ⟨rfl,rfl⟩

def forBinding := join .ForBinding [bind yieldTok]

theorem for_var_first (rhs : Node) :
    let tree := join .ForInOfStatement [word [102,111,114],.terminal [lp],word [118,97,114],
      forBinding,word [111,102],join .AssignmentExpression [rhs],.terminal [rp],varStmt awaitTok]
    varDeclaredNames tree = .ok [y,a] ∧
    varScopedDeclarations tree = .ok [forBinding,varDecl awaitTok] := ⟨rfl,rfl⟩

theorem for_lexical_not_var (rhs : Node) :
    let tree := join .ForInOfStatement [word [102,111,114],.terminal [lp],
      join .ForDeclaration [join .LetOrConst [.terminal [letTok]],forBinding],word [111,102],
      join .AssignmentExpression [rhs],.terminal [rp],varStmt awaitTok]
    varDeclaredNames tree = .ok [a] ∧
    varScopedDeclarations tree = .ok [varDecl awaitTok] := ⟨rfl,rfl⟩

theorem annex_b_for_in (init rhs : Node) :
    let tree := join .ForInOfStatement [word [102,111,114],.terminal [lp],word [118,97,114],
      bind yieldTok,join .Initializer [init],word [105,110],join .Expression [rhs],
      .terminal [rp],varStmt awaitTok]
    varScopedDeclarations tree = .ok [bind yieldTok,varDecl awaitTok] := rfl

def labelled (tok : Token) (s : Node) : Node :=
  join .Statement [join .LabelledStatement [join .LabelIdentifier [.terminal [tok]],
    word [58],join .LabelledItem [s]]]

theorem labelled_functions (tokens : Stream) (env : Env) (children : List Node) :
    let f := Node.production .FunctionDeclaration tokens env children
    let one := stmtList (labelled awaitTok f)
    let two := stmtList (labelled yieldTok (labelled awaitTok f))
    lexicallyScopedDeclarations one = .ok [f] ∧
    lexicallyScopedDeclarations two = .ok [] ∧
    topLevelVarScopedDeclarations one = .ok [f] ∧
    topLevelVarScopedDeclarations two = .ok [f] ∧
    varScopedDeclarations two = .ok [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem invalid_is_not_empty :
    (boundNames (join .BindingList [])).toOption = none ∧
    (lexicallyDeclaredNames (join .StatementList [])).toOption = none ∧
    (declarationPart (join .Declaration [])).toOption = none := ⟨rfl,rfl,rfl⟩

def asyncTok : Token := ⟨[97,115,121,110,99],false,[]⟩
def asyncParse : Parse {} .AsyncArrowHead [] [asyncTok,lp,rp] := by
  refine Derivation.call (part := [asyncTok,lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := asyncTok) rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  exact Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

theorem async_cover (env : Env) (children : List Node) :
    BoundNames {} (.production .CoverCallExpressionAndAsyncArrowHead [asyncTok,lp,rp] env children) [] :=
  .asyncArrow _ rfl asyncParse rfl

def casesPart (test body : Node) :=
  join .CaseClauses [join .CaseClause [word [99,97,115,101],join .Expression [test],
    word [58],body]]

theorem case_order (test : Node) :
    let middle := join .DefaultClause [word [100,101,102,97,117,108,116],word [58],root functionList]
    let tree := join .CaseBlock [.terminal [lb],casesPart test (root lexicalList),middle,
      casesPart test (root lexicalList),.terminal [rb]]
    lexicallyDeclaredNames tree = .ok [a,y,a] ∧
    (lexicallyScopedDeclarations tree).map (List.map Node.symbol) =
      .ok [some .LexicalDeclaration,some .FunctionDeclaration,some .LexicalDeclaration] ∧
    varDeclaredNames tree = .ok [] := ⟨rfl,rfl,rfl⟩

theorem using_declaration (init : Node) :
    let binding := join .LexicalBinding [bind yieldTok,join .Initializer [init]]
    let decl := join .Declaration [join .LexicalDeclaration [join .UsingDeclaration
      [.terminal [useTok],join .BindingList [binding],.terminal [semi]]]]
    isUsingDeclaration decl = .ok true ∧
    isAwaitUsingDeclaration decl = .ok false ∧
    isConstantDeclaration decl = .ok true ∧
    boundNames decl = .ok [y] := ⟨rfl,rfl,rfl,rfl⟩

theorem default_expression (exp : Node) :
    let d := join .ExportDeclaration [.terminal [ModuleSyntax.kwExport],.terminal [ModuleSyntax.kwDefault],
      join .AssignmentExpression [exp],.terminal [semi]]
    let item := join .ModuleItem [d]
    lexicallyScopedDeclarations item = .ok [d] ∧
    lexicallyDeclaredNames item = .ok [syntheticDefault] ∧
    varDeclaredNames item = .ok [] ∧
    isConstantDeclaration d = .ok false := ⟨rfl,rfl,rfl,rfl⟩

theorem anonymous_default_once (classTail : Node) :
    let cls := Node.production .ClassDeclaration [] (fun p => p == .Default)
      [.terminal [ModuleSyntax.kwClass],join .ClassTail [classTail]]
    let d := join .ExportDeclaration [.terminal [ModuleSyntax.kwExport],.terminal [ModuleSyntax.kwDefault],cls]
    boundNames d = .ok [syntheticDefault] ∧
    lexicallyScopedDeclarations d = .ok [cls] := ⟨rfl,rfl⟩

theorem export_var :
    let vs := join .VariableStatement [word [118,97,114],
      join .VariableDeclarationList [varDecl yieldTok],.terminal [semi]]
    let item := join .ModuleItem [join .ExportDeclaration [.terminal [ModuleSyntax.kwExport],vs]]
    lexicallyDeclaredNames item = .ok [] ∧
    lexicallyScopedDeclarations item = .ok [] ∧
    varDeclaredNames item = .ok [y] ∧
    varScopedDeclarations item = .ok [varDecl yieldTok] := ⟨rfl,rfl,rfl,rfl⟩

end Checks.Declarations

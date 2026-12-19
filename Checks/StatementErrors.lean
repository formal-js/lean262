import Ecma262.Grammar.StatementErrors
import Checks.Classes

namespace Checks.StatementErrors
open Ecma262 Ecma262.Grammar Ecma262.Grammar.StatementErrors
open Checks.Classes (prod word identifier)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def legacy : Config := {annexB := true}
def forTok : Token := {text := [102,111,114]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}
def varTok : Token := {text := [118,97,114]}
def nameTok : Token := {text := [121,105,101,108,100],leading := [32]}
def eqTok : Token := {text := [61]}
def thisTok : Token := {text := [116,104,105,115]}
def inTok : Token := {text := [105,110],leading := [32]}
def rightTok : Token := {thisTok with leading := [32]}
def semi : Token := {text := [59]}
def headTokens := [forTok,lp,varTok,nameTok,eqTok,thisTok,inTok,rightTok,rp,semi]
def name : JSString := ⟨[121,105,101,108,100],by decide⟩

def thisRhs (env : Env) (t : Token) (tail : Stream) (h : t.text = thisTok.text) :
    Derivation legacy (productions legacy) env
      [.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]] (t::tail) tail := by
  iterate 20 refine Derivation.call (part := [t]) (ts := tail) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .word (t := t) (by rw [h]; rfl) .done

/-- Parse the Annex B production `for (var yield=this in this);` using
the actual extra alternative, including ~In on the initializer. -/
def initialized : Parse legacy .ForInOfStatement [] headTokens := by
  refine Derivation.call (part := headTokens) (ts := [])
    (r := ⟨[],[.word [102,111,114],.word [40],.word [118,97,114],
      .call .BindingIdentifier [.pass .Yield,.pass .Await],
      .call .Initializer [.off .In,.pass .Yield,.pass .Await],.word [105,110],
      .call .Expression [.on .In,.pass .Yield,.pass .Await],.word [41],
      .call .Statement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine .word (t := forTok) rfl (.word (t := lp) rfl (.word (t := varTok) rfl ?_))
  refine Derivation.call (part := [nameTok]) (ts := [eqTok,thisTok,inTok,rightTok,rp,semi])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := nameTok) rfl .done) rfl ?_
  refine Derivation.call (part := [eqTok,thisTok]) (ts := [inTok,rightTok,rp,semi])
    (r := ⟨[],_,.always⟩) (.head _) (by simp)
    (.word (t := eqTok) rfl (thisRhs _ thisTok _ rfl)) rfl (.word (t := inTok) rfl ?_)
  refine Derivation.call (part := [rightTok]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (thisRhs _ rightTok _ rfl) rfl (.word (t := rp) rfl ?_)
  refine Derivation.call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := semi) rfl .done

theorem legacy_header :
    validStatements legacy false false (root initialized) = .ok () ∧
    validStatements {} true true (root initialized) = .error .syntaxError ∧
    validStatements {legacy with strict := true} true true (root initialized) = .error .syntaxError ∧
    validStatements {legacy with moduleGoal := true} true true (root initialized) = .error .syntaxError ∧
    varDeclaredNames (root initialized) = .ok [name] ∧
    (varScopedDeclarations (root initialized)).map (List.map Node.symbol) =
      .ok [some .BindingIdentifier] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem strict_grammar_excludes_initialized (cfg : Config) (strict : cfg.strict = true) :
    productions cfg .ForInOfStatement = rulesForInOfStatement := by
  simp [productions,strict]

/- Parse-node views for name and collision checks. -/
def binding (id : Node) :=
  prod .BindingIdentifier [prod .Identifier [
    .token .IdentifierName {text := id.span.flatMap Token.text} [id]]]

def x := binding (identifier [120])
def escapedX := binding (identifier [92,117,48,48,55,56])
def y := binding (identifier [121])
def letId := binding (identifier [108] [101,116])
def initializer := prod .Initializer [word [61],prod .AssignmentExpression [word [116,104,105,115]]]
def variableNode (id : Node) := prod .VariableDeclaration [id]
def varStmt (id : Node) := prod .Statement [prod .VariableStatement [
  word varTok.text,prod .VariableDeclarationList [variableNode id],word semi.text]]
def item (statement : Node) := prod .StatementListItem [statement]
def block (entry : Node) := prod .Block [word [123],prod .StatementList [entry],word [125]]
def catchNode (param body : Node) := prod .Catch [word [99,97,116,99,104], word [40],
  prod .CatchParameter [param],word [41],body]
def elem (id : Node) :=
  prod .BindingElisionElement [prod .BindingElement [prod .SingleNameBinding [id]]]
def arrayPattern (elements : List Node) :=
  prod .BindingPattern [prod .ArrayBindingPattern ([word [91]] ++ elements ++ [word [93]])]
def singleton := arrayPattern [prod .BindingElementList [elem x]]
def repeated := arrayPattern [prod .BindingElementList [
  prod .BindingElementList [elem x],word [44],elem escapedX]]

def bindingList (id : Node) (init : Bool) :=
  prod .BindingList [prod .LexicalBinding (id :: if init then [initializer] else [])]
def lexical (constant : Bool) (list : Node) := prod .LexicalDeclaration [
  prod .LetOrConst [word (if constant then [99,111,110,115,116] else [108,101,116])],
  list,word [59]]
def declared (lex : Node) := item (prod .Declaration [lex])

theorem catch_early_errors :
    let body := block (item (varStmt escapedX))
    checkCatch false (catchNode x body) = .error .syntaxError ∧
    checkCatch true (catchNode x body) = .ok () ∧
    validStatements {strict := true} false true (catchNode x body) = .ok () ∧
    checkCatch true (catchNode singleton body) = .error .syntaxError ∧
    checkCatch true (catchNode repeated (block (item (varStmt y)))) = .error .syntaxError ∧
    checkCatch true (catchNode x (block (declared (lexical false (bindingList x false))))) =
      .error .syntaxError ∧
    checkCatch false (prod .Catch [word [99,97,116,99,104],body]) = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem lexical_early_errors :
    checkLexical (lexical false (bindingList x false)) = .ok () ∧
    checkLexical (lexical true (bindingList x false)) = .error .syntaxError ∧
    checkLexical (lexical false (bindingList letId true)) = .error .syntaxError ∧
    checkLexical (lexical true (bindingList repeated true)) = .error .syntaxError ∧
    checkLexical (lexical false (prod .BindingList [
      bindingList x true,word [44],prod .LexicalBinding [escapedX]])) = .error .syntaxError ∧
    checkLexical (prod .UsingDeclaration [word [117,115,105,110,103],bindingList x false,
      word [59]]) = .error .syntaxError ∧
    checkLexical (prod .AwaitUsingDeclaration [prod .AwaitUsingDeclarationHead [
      word [97,119,97,105,116],word [117,115,105,110,103]],bindingList x true,word [59]]) = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem var_declarations :
    let declarations := prod .VariableDeclarationList [
      prod .VariableDeclarationList [variableNode x],word [44],variableNode escapedX]
    validStatements {} false false (prod .VariableStatement
      [word varTok.text,declarations,word semi.text]) = .ok () ∧
    checkVariable (prod .VariableDeclaration [repeated,initializer]) = .ok () ∧
    checkVariable (prod .VariableDeclaration [singleton]) =
      .error (.invalidTree (some .VariableDeclaration)) :=
  ⟨rfl,rfl,rfl⟩

def classic (head body : Node) := prod .ForStatement [
  word forTok.text,word [40],head,word [59],word [41],body]
def forOf (head body : Node) := prod .ForInOfStatement [
  word forTok.text,word [40],prod .ForDeclaration [
    prod .LetOrConst [word [108,101,116]],prod .ForBinding [head]],
  word [111,102],prod .AssignmentExpression [],word [41],body]

theorem header_scope :
    checkIteration {} false (classic (lexical false (bindingList x false)) (varStmt escapedX)) =
      .error .syntaxError ∧
    checkIteration {} false (classic (lexical true (bindingList (arrayPattern []) true))
      (varStmt x)) = .ok () ∧
    checkIteration {} false (forOf x (varStmt y)) = .ok () ∧
    checkIteration {} false (forOf x (varStmt escapedX)) = .error .syntaxError ∧
    checkIteration {} false (forOf repeated (varStmt y)) = .error .syntaxError ∧
    checkIteration {} false (forOf letId (varStmt y)) = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def usingItem := declared (prod .LexicalDeclaration [prod .UsingDeclaration [
  word [117,115,105,110,103],bindingList x true,word [59]]])

theorem direct_using :
    containsUsing (prod .StatementList [usingItem]) = true ∧
    containsUsing (prod .StatementList [item (prod .Statement [prod .BlockStatement [
      block usingItem]])]) = false ∧
    validStatementNode {} false false (prod .DefaultClause [
      word [100,101,102,97,117,108,116],word [58],prod .StatementList [usingItem]]) =
      .error .syntaxError :=
  ⟨rfl,rfl,rfl⟩

end Checks.StatementErrors

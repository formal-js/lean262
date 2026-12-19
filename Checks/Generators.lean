import Ecma262.Grammar.Generators

namespace Checks.Generators
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def asyncTok : Token := {text := [97,115,121,110,99]}
def fn : Token := {text := [102,117,110,99,116,105,111,110],leading := [32]}
def star : Token := {text := [42]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}
def lb : Token := {text := [123]}
def rb : Token := {text := [125]}
def y : Token := {text := [121,105,101,108,100]}
def later : Token := {y with lineBefore := true,leading := [10]}

def defaultTokens := [asyncTok,fn,star,lp,rp,lb,rb]

def defaultAsync : Parse {} .AsyncGeneratorDeclaration [.on .Default] defaultTokens := by
  refine Derivation.call (part := defaultTokens) (ts := []) (r := ⟨[(.Default,true)],_,.always⟩)
    (.tail _ (.head _)) ?_
    (.word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl
      (.word (t := star) rfl (.word (t := lp) rfl ?_))))) rfl .done
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

theorem default_export :
    boundNames (root defaultAsync) = .ok [syntheticDefault] ∧
    validGenerators .module (root defaultAsync) = .ok () := ⟨rfl,rfl⟩

def anonymous : Parse {} .GeneratorExpression [] [fn,star,lp,rp,lb,rb] := by
  refine Derivation.call (part := [fn,star,lp,rp,lb,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp)
    (.word (t := fn) rfl (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))) rfl .done
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

theorem anonymous_expression :
    (GeneratorDefinition.ofNode (root anonymous)).map GeneratorDefinition.binding = .ok none ∧
    validGenerators .script (root anonymous) = .ok () := ⟨rfl,rfl⟩

def bare : Parse {} .YieldExpression [] [y] := by
  exact Derivation.call (part := [y]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := y) rfl .done) rfl .done

def delegated : Parse {} .YieldExpression [] [y,star,later] := by
  refine Derivation.call (part := [y,star,later]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.word (t := y) rfl (.noLT rfl (.word (t := star) rfl ?_))) rfl .done
  refine Derivation.call (part := [later]) (ts := []) (r := ⟨[(.Yield,true)],_,.always⟩)
    (.tail _ (.head _)) ?_ ?_ rfl .done
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  exact Derivation.call (part := [later]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := later) rfl .done) rfl .done

theorem bare_yield : generatorYield (root bare) = .ok .bare := rfl

theorem yield_star_before_line_break :
    ∃ x, generatorYield (root delegated) = .ok (.delegated x) ∧ x.span = [later] :=
  ⟨_,rfl,rfl⟩

theorem no_yield_in_formals (g : GeneratorDefinition)
    (h : containsNonterminal g.params .YieldExpression = true) :
    g.validReferences = false := by simp [GeneratorDefinition.validReferences,h]

theorem no_await_in_async_formals (g : GeneratorDefinition)
    (a : g.asynchronous = true) (h : containsNonterminal g.params .AwaitExpression = true) :
    g.validReferences = false := by simp [GeneratorDefinition.validReferences,a,h]

theorem no_direct_super (g : GeneratorDefinition) (h : g.hasDirectSuper = true) :
    g.validReferences = false := by simp [GeneratorDefinition.validReferences,h]

theorem no_super_property_outside_methods (g : GeneratorDefinition)
    (h : g.isMethod = false) (p : containsNonterminal g.body .SuperProperty = true) :
    g.validReferences = false := by simp [GeneratorDefinition.validReferences,h,p]

/- Focused production views to test the interaction of early errors. -/
def prod (nt : NT) (xs : List Node) :=
  Node.production nt (xs.flatMap Node.span) (fun _ => false) xs

def word (ps : List CodePoint) := Node.terminal [{text := ps}]
def ident (first : List CodePoint) (rest : List CodePoint) : Node :=
  let start := Node.production .IdentifierStart (input first) (fun _ => false) []
  let parts := rest.map fun p => Node.production .IdentifierPart (input [p]) (fun _ => false) []
  let id := Node.production .IdentifierName (input (first ++ rest)) (fun _ => false) (start::parts)
  prod .BindingIdentifier [prod .Identifier [.token .IdentifierName {text := first ++ rest} [id]]]

def x := ident [120] []
def escapedEval := ident [92,117,48,48,54,53] [118,97,108]
def args := ident [97] [114,103,117,109,101,110,116,115]

def param (name : Node) (init : Option Node := none) :=
  let rhs := init.toList.map fun e => prod .Initializer [word [61],prod .AssignmentExpression [e]]
  prod .FormalParameter [prod .BindingElement [prod .SingleNameBinding (name :: rhs)]]

def one (name : Node) (init : Option Node := none) :=
  prod .FormalParameters [prod .FormalParameterList [param name init]]

def repeated (init : Option Node := none) :=
  prod .FormalParameterList [prod .FormalParameterList [param x init],word [44],param x]

def statements (item : Node) := prod .StatementList [prod .StatementListItem [item]]
def expr (node : Node) :=
  statements (prod .Statement [prod .ExpressionStatement [node,word [59]]])

def strictStmt := expr (.token .StringLiteral {text := [39,117,115,101,32,115,116,114,105,99,116,39]} [])

def body (asynchronous : Bool) (stmts : Option Node) :=
  prod (if asynchronous then .AsyncGeneratorBody else .GeneratorBody)
    [prod .FunctionBody [prod .FunctionStatementList stmts.toList]]

def standalone (a : Bool) (params : Node) (stmts : Option Node) (name : Option Node := none) :=
  prod (if a then .AsyncGeneratorExpression else .GeneratorExpression)
    ((if a then [.terminal [asyncTok]] else []) ++ [.terminal [fn],.terminal [star]] ++ name.toList ++
    [.terminal [lp],params,.terminal [rp],.terminal [lb],body a stmts,.terminal [rb]])

def method (a : Bool) (params : Node) (stmts : Option Node) :=
  prod (if a then .AsyncGeneratorMethod else .GeneratorMethod)
    ((if a then [.terminal [asyncTok]] else []) ++
     [.terminal [star],prod .ClassElementName [prod .PropertyName [prod .LiteralPropertyName [
       .token .IdentifierName {text := [109]} []]]],.terminal [lp],
       prod .UniqueFormalParameters [params],.terminal [rp],.terminal [lb],body a stmts,.terminal [rb]])

def dup := prod .FormalParameters [repeated]
def initOne := one x (some (word [49]))
def rest := prod .FunctionRestParameter [prod .BindingRestElement [word [46,46,46],x]]

theorem duplicate_policy :
    validGenerator false (standalone false dup none) = .ok true ∧
    validGenerator true (standalone false dup none) = .ok false ∧
    validGenerator false (standalone true dup (some strictStmt)) = .ok false ∧
    validGenerator false (method false dup none) = .ok false ∧
    validGenerator false (method true dup none) = .ok false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem parameter_alternatives :
    let list := repeated (some (word [49]))
    let plain := prod .FormalParameters [list]
    let trailing := prod .FormalParameters [list,word [44]]
    let withRest := prod .FormalParameters [list,word [44],rest]
    GeneratorDefinition.requiresUniqueParameters false plain = true ∧
    GeneratorDefinition.requiresUniqueParameters false trailing = false ∧
    GeneratorDefinition.requiresUniqueParameters false withRest = false ∧
    GeneratorDefinition.requiresUniqueParameters true trailing = true ∧
    GeneratorDefinition.requiresUniqueParameters true withRest = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem strict_directive_vs_inheritance :
    validGenerator true (standalone false initOne none) = .ok true ∧
    validGenerator false (standalone false initOne (some strictStmt)) = .ok false ∧
    validGenerator false (method true initOne (some strictStmt)) = .ok false :=
  ⟨rfl,rfl,rfl⟩

theorem strict_function_binding :
    validGenerator false (standalone false (one x) none (some escapedEval)) = .ok true ∧
    validGenerator false (standalone false (one x) (some strictStmt) (some escapedEval)) =
      .ok false ∧
    validGenerators .module (standalone true (one x) none (some args)) = .error .syntaxError :=
  ⟨rfl,rfl,rfl⟩

def lexical :=
  statements (prod .Declaration [prod .LexicalDeclaration [
    prod .LetOrConst [word [108,101,116]],prod .BindingList [prod .LexicalBinding [x]],word [59]]])
def varStmt :=
  statements (prod .Statement [prod .VariableStatement [
    word [118,97,114],prod .VariableDeclarationList [prod .VariableDeclaration [x]],word [59]]])

theorem lexical_collision :
    validGenerator false (method false (one x) (some lexical)) = .ok false ∧
    validGenerator true (standalone true (one x) (some varStmt)) = .ok true :=
  ⟨rfl,rfl⟩

def superProperty := prod .SuperProperty [word [115,117,112,101,114],word [46],
  .token .IdentifierName {text := [120]} []]
def superCall := prod .SuperCall [word [115,117,112,101,114],prod .Arguments [.terminal [lp],.terminal [rp]]]

theorem method_home_object :
    validGenerator false (method true (one x (some superProperty)) (some (expr superProperty))) =
      .ok true ∧
    validGenerator false (standalone true (one x) (some (expr superProperty))) = .ok false ∧
    validGenerator false (method false (one x) (some (expr superCall))) = .ok false ∧
    validGenerator false (method true (one x (some superCall)) none) = .ok false :=
  ⟨rfl,rfl,rfl,rfl⟩

def coveredAwait := prod .UnaryExpression [prod .CoverAwaitExpressionAndAwaitUsingDeclarationHead [
  word [97,119,97,105,116],prod .UnaryExpression [word [49]]]]

theorem restricted_formals :
    validGenerator false (method true (one x (some coveredAwait)) none) = .ok false ∧
    validGenerator false (standalone false (one x (some (root bare))) none) = .ok false ∧
    validGenerator false (method false (one x (some (root delegated))) none) = .ok false :=
  ⟨rfl,rfl,rfl⟩

theorem nested_generator_scope :
    let inner := standalone false (one x) (some (expr (root bare)))
    let bad := standalone false (one x (some (root bare))) none
    validGenerators .script (standalone false (one x (some inner)) none) = .ok () ∧
    validGenerators .script (standalone false (one x (some bad)) none) = .error .syntaxError :=
  ⟨rfl,rfl⟩

def yielded (t : Token) := prod .YieldExpression [.terminal [y],prod .AssignmentExpression [
  prod .YieldExpression [.terminal [t]]]]

theorem restricted_yield_gap :
    (∃ x, generatorYield (yielded y) = .ok (.value x) ∧ x.span = [y]) ∧
    generatorYield (yielded later) = .error .syntaxError :=
  ⟨⟨_,rfl,rfl⟩,rfl⟩

def named (binding : Node) (items : Option Node) :=
  prod .GeneratorDeclaration [.terminal [fn],.terminal [star],binding,.terminal [lp],one x,
    .terminal [rp],.terminal [lb],body false items,.terminal [rb]]

theorem declaration_binding :
    validGenerator false (named args none) = .ok true ∧
    validGenerator false (named args (some strictStmt)) = .ok false ∧
    validGenerators .module (named escapedEval none) = .error .syntaxError :=
  ⟨rfl,rfl,rfl⟩

def badBreak := statements (prod .Statement [prod .BreakStatement [
  word [98,114,101,97,107],word [59]]])

theorem generator_is_a_label_boundary :
    validGenerator false (named x (some badBreak)) = .ok false ∧
    validGenerator false (method true (one x) (some badBreak)) = .ok false :=
  ⟨rfl,rfl⟩

end Checks.Generators

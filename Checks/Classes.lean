import Ecma262.Grammar.Classes

namespace Checks.Classes
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Classes

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def hashX : Token := { text := [35,120] }
def semi : Token := { text := [59] }
def xName : JSString := ⟨[35,120], by decide⟩

/-- Real syntactic and lexical derivations for the private field #x;. -/
def parsed : Parse {} .ClassElement [] [hashX,semi] := by
  refine Derivation.call (part := [hashX,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [hashX]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [hashX]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl (.skip .done)
  refine Derivation.call (part := input [35,120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [35]) (ts := input [120]) rfl ?_) rfl .done
  iterate 4 refine Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char rfl .done

theorem parsed_private_field :
    privateBoundIdentifiers (root parsed) = [xName] ∧
    classElementKind (root parsed) = .nonConstructorMethod ∧
    isStatic (root parsed) = false ∧ validClassElement (root parsed) = true := by decide +kernel

def prod (nt : NT) (cs : List Node) : Node :=
  .production nt (cs.flatMap Node.span) (fun _ => false) cs

def word (ps : Source) : Node := .terminal [{text := ps}]

def identifier (start : Source) (rest : Source := []) : Node :=
  let first := prod .IdentifierName [prod .IdentifierStart [word start]]
  rest.foldl (fun prev p => prod .IdentifierName [prev,prod .IdentifierPart [word [p]]]) first

def privateId (id : Node) : Node :=
  let lexical := prod .PrivateIdentifier [word [35],id]
  .token .PrivateIdentifier {text := lexical.span.flatMap Token.text} [lexical]

def publicKey (id : Node) : Node :=
  let t := Node.token .IdentifierName {text := id.span.flatMap Token.text} [id]
  prod .ClassElementName [prod .PropertyName [prod .LiteralPropertyName [t]]]

def privateKey (id : Node) : Node := prod .ClassElementName [privateId id]

def x := identifier [120]
def escapedX := identifier [92,117,48,48,55,56]
def y := identifier [121]
def ctorId := identifier [99] [111,110,115,116,114,117,99,116,111,114]
def protoId := identifier [112] [114,111,116,111,116,121,112,101]
def ctor := publicKey ctorId
def proto := publicKey protoId
def staticWord := word [115,116,97,116,105,99]

def element (member : Node) (static := false) : Node :=
  prod .ClassElement ((if static then [staticWord] else []) ++ [member] ++
    (if member.symbol == some .FieldDefinition then [word [59]] else []))

def field (key : Node) (init : Option Node := none) := prod .FieldDefinition
  ([key] ++ (init.map fun expr => prod .Initializer [word [61],expr]).toList)

def method (key : Node) (body : List Node := []) (params : List Node := []) :=
  prod .MethodDefinition [key,word [40],prod .UniqueFormalParameters params,word [41],
    word [123],prod .FunctionBody body,word [125]]

def getter (key : Node) := prod .MethodDefinition [word [103,101,116],key,word [40],
  word [41],word [123],prod .FunctionBody [],word [125]]
def setter (key : Node) := prod .MethodDefinition [word [115,101,116],key,word [40],
  prod .PropertySetParameterList [],word [41],word [123],prod .FunctionBody [],word [125]]

def classBody (head : Node) (rest : List Node := []) :=
  prod .ClassBody [rest.foldl (fun acc e => prod .ClassElementList [acc,e])
    (prod .ClassElementList [head])]

def classTail (body : Node) (base : Option Node := none) :=
  prod .ClassTail ((base.map fun b => prod .ClassHeritage [word [101,120,116,101,110,100],b]).toList
    ++ [word [123],body,word [125]])

def getX := element (getter (privateKey escapedX))
def setX := element (setter (privateKey x))
def staticSetX := element (setter (privateKey x)) true
def fieldX := root parsed

theorem duplicate_exception :
    validClassBody (classBody getX [setX]) = true ∧
    validClassBody (classBody setX [getX]) = true ∧
    validClassBody (classBody getX [staticSetX]) = false ∧
    validClassBody (classBody getX [getX]) = false ∧
    validClassBody (classBody getX [setX,fieldX]) = false ∧
    validClassBody (classBody fieldX [setX]) = false := by decide +kernel

def useX := prod .OptionalChain [word [63,46],privateId escapedX]
def useY := prod .RelationalExpression [privateId y,word [105,110],prod .ShiftExpression []]
def withY := element (field (privateKey y) (some useX))

theorem private_scope :
    allPrivateIdentifiersValid useX [] = false ∧
    allPrivateIdentifiersValid useX [xName] = true ∧
    allPrivateIdentifiersValid (classTail (classBody withY [fieldX])) [] = true ∧
    allPrivateIdentifiersValid (classTail (classBody fieldX) (some useX)) [] = false ∧
    allPrivateIdentifiersValid (classTail (classBody fieldX) (some useX)) [xName] = true ∧
    allPrivateIdentifiersValid useY [xName] = false := by decide +kernel

def nested := prod .ClassExpression [word [99,108,97,115,115],classTail (classBody withY)]
def withNested := element (field (privateKey x) (some nested))

theorem nested_private_scope :
    privateBoundIdentifiers (classBody withNested) = [xName] ∧
    allPrivateIdentifiersValid nested [] = false ∧
    allPrivateIdentifiersValid (classBody withNested) [] = true ∧
    allPrivateIdentifiersValid (classBody withNested [element (method ctor [useY])]) [] = false :=
  by decide +kernel

def direct := prod .SuperCall [word [115,117,112,101,114],prod .Arguments [word [40],word [41]]]
def directCtor := element (method ctor [direct])
def ordinaryCtor := element (method ctor)
def staticCtor := element (method ctor) true
def computed := prod .ClassElementName [prod .PropertyName [prod .ComputedPropertyName
  [word [91],prod .AssignmentExpression [direct],word [93]]]]
def emptyElement := prod .ClassElement [word [59]]

theorem constructor_lookup :
    classElementKind ordinaryCtor = .constructorMethod ∧
    classElementKind staticCtor = .nonConstructorMethod ∧
    classElementKind emptyElement = .empty ∧
    classElementKind (element (method computed)) = .nonConstructorMethod ∧
    classHasDirectSuper (method computed) = false ∧
    classHasDirectSuper (method ctor [] [direct]) = true := by decide +kernel

theorem ordered_elements :
    constructorMethod (classBody fieldX [staticCtor,emptyElement,directCtor,ordinaryCtor]) =
      some directCtor ∧
    nonConstructorElements (classBody fieldX [staticCtor,emptyElement,directCtor,ordinaryCtor]) =
      [fieldX,staticCtor] := ⟨rfl,rfl⟩

theorem class_errors :
    validClassTail (classTail (classBody directCtor)) = false ∧
    validClassTail (classTail (classBody directCtor) (some (prod .LeftHandSideExpression []))) = true ∧
    validClassBody (classBody ordinaryCtor [staticCtor]) = true ∧
    validClassBody (classBody ordinaryCtor [ordinaryCtor]) = false ∧
    validClassElement (element (getter ctor)) = false ∧
    validClassElement (element (method ctor [direct]) true) = false ∧
    validClassElement (element (method proto [direct])) = false := by decide +kernel

theorem field_errors :
    validClassElement (element (field ctor)) = false ∧
    validClassElement (element (field (privateKey ctorId))) = false ∧
    validClassElement (element (field proto)) = true ∧
    validClassElement (element (field proto) true) = false ∧
    validClassElement (element (method proto) true) = false ∧
    validClassElement (element (field proto (some direct))) = false := by decide +kernel

def argName := identifier [97] [114,103,117,109,101,110,116,115]
def argRef := prod .IdentifierReference [prod .Identifier [
  .token .IdentifierName {text := argName.span.flatMap Token.text} [argName]]]

theorem arguments_boundaries :
    containsArguments argRef = true ∧
    containsArguments (method ctor [argRef]) = false ∧
    containsArguments (method (prod .ClassElementName [prod .PropertyName [
      prod .ComputedPropertyName [argRef]]])) = true ∧
    validClassElement (element (field proto (some (prod .ArrowFunction [argRef])))) = false ∧
    validClassElement (element (field proto (some (prod .FunctionExpression [argRef])))) = true :=
  by decide +kernel

def staticBlock (xs : List Node) := element (prod .ClassStaticBlock [staticWord,word [123],
  prod .ClassStaticBlockBody [prod .ClassStaticBlockStatementList xs],word [125]])
def exprStmt (expr : Node) := prod .StatementList [prod .StatementListItem [prod .Statement [
  prod .ExpressionStatement [prod .Expression [expr],word [59]]]]]
def awaitExpr := prod .AwaitExpression [word [97,119,97,105,116],prod .UnaryExpression []]

theorem static_block_errors :
    isStatic (staticBlock []) = true ∧ validClassElement (staticBlock []) = true ∧
    validClassElement (staticBlock [exprStmt (prod .FunctionExpression [argRef])]) = true ∧
    validClassElement (staticBlock [exprStmt argRef]) = false ∧
    validClassElement (staticBlock [exprStmt direct]) = false ∧
    validClassElement (staticBlock [exprStmt awaitExpr]) = false := by decide +kernel

def nameX := prod .Identifier [.token .IdentifierName {text := [120]} [x]]
def bindX := prod .BindingIdentifier [nameX]
def letX := prod .StatementListItem [prod .Declaration [prod .LexicalDeclaration [
  prod .LetOrConst [word [108,101,116]],prod .BindingList [prod .LexicalBinding [bindX]],word [59]]]]
def varX := prod .StatementListItem [prod .Statement [prod .VariableStatement [word [118,97,114],
  prod .VariableDeclarationList [prod .VariableDeclaration [bindX]],word [59]]]]
def breakX := prod .StatementListItem [prod .Statement [prod .BreakStatement [
  word [98,114,101,97,107],prod .LabelIdentifier [nameX],word [59]]]]
def twoItems (a b : Node) := prod .StatementList [prod .StatementList [a],b]

theorem static_scope :
    validClassElement (staticBlock [prod .StatementList [letX]]) = true ∧
    validClassElement (staticBlock [twoItems varX varX]) = true ∧
    validClassElement (staticBlock [twoItems letX letX]) = false ∧
    validClassElement (staticBlock [twoItems letX varX]) = false ∧
    validClassElement (staticBlock [prod .StatementList [breakX]]) = false := by decide +kernel

def bigintKey :=
  let tree := prod .NumericLiteral [prod .DecimalBigIntegerLiteral [word [55,110]]]
  let token := Node.token .NumericLiteral {text := [55,110]} [tree]
  prod .ClassElementName [prod .PropertyName [prod .LiteralPropertyName [token]]]
def keysExample := classBody fieldX [element (field bigintKey),staticCtor,
    element (method computed),ordinaryCtor,emptyElement]

theorem prototype_order (choice : NumericText.Choice) :
    PrototypePropertyNameList choice keysExample [⟨[55],by decide⟩,constructorName] := by
  change BigInt.ToString 7 decimal ⟨[55],by decide⟩ ∧ constructorName = constructorName ∧ True
  refine ⟨?_,rfl,trivial⟩
  rw [BigInt.ToString,BigInt.render,digits]
  rfl

theorem any_rounding {choice : NumericText.Choice} {names : List JSString}
    (h : PrototypePropertyNameList choice keysExample names) : names.count constructorName = 1 :=
  (count_constructor h).symm.trans (by decide +kernel)

end Checks.Classes

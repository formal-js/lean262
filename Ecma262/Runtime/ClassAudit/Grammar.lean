module

public import Ecma262.Runtime.LoopAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar LoopAudit

def symbols : List NT := [.ClassDeclaration,.ClassExpression,.ClassTail,.ClassHeritage,.ClassBody,.ClassElementList,.ClassElement,.FieldDefinition,.ClassElementName,.ClassStaticBlock,.ClassStaticBlockBody,.ClassStaticBlockStatementList]

/-- The admissible direct children of each class production, preserving
the distinction between a private identifier and a computed property. -/
inductive Form : NT → List Slot → Prop
  | decl : Form .ClassDeclaration [.word [99,108,97,115,115],.call .BindingIdentifier,.call .ClassTail]
  | anon : Form .ClassDeclaration [.word [99,108,97,115,115],.call .ClassTail]
  | expressionSkip : Form .ClassExpression [.word [99,108,97,115,115],.call .ClassTail]
  | expressionTake : Form .ClassExpression [.word [99,108,97,115,115],.call .BindingIdentifier,.call .ClassTail]
  | tailSkipSkip : Form .ClassTail [.word [123],.word [125]]
  | tailSkipTake : Form .ClassTail [.word [123],.call .ClassBody,.word [125]]
  | tailTakeSkip : Form .ClassTail [.call .ClassHeritage,.word [123],.word [125]]
  | tailTakeTake : Form .ClassTail [.call .ClassHeritage,.word [123],.call .ClassBody,.word [125]]
  | heritage : Form .ClassHeritage [.word [101,120,116,101,110,100,115],.call .LeftHandSideExpression]
  | body : Form .ClassBody [.call .ClassElementList]
  | one : Form .ClassElementList [.call .ClassElement]
  | more : Form .ClassElementList [.call .ClassElementList,.call .ClassElement]
  | method : Form .ClassElement [.call .MethodDefinition]
  | staticMethod : Form .ClassElement [.word [115,116,97,116,105,99],.call .MethodDefinition]
  | field : Form .ClassElement [.call .FieldDefinition,.word [59]]
  | staticField : Form .ClassElement [.word [115,116,97,116,105,99],.call .FieldDefinition,.word [59]]
  | block : Form .ClassElement [.call .ClassStaticBlock]
  | empty : Form .ClassElement [.word [59]]
  | fieldDefSkip : Form .FieldDefinition [.call .ClassElementName]
  | fieldDefTake : Form .FieldDefinition [.call .ClassElementName,.call .Initializer]
  | publicKey : Form .ClassElementName [.call .PropertyName]
  | privateKey : Form .ClassElementName [.call .PrivateIdentifier]
  | staticBlock : Form .ClassStaticBlock [.word [115,116,97,116,105,99],.word [123],.call .ClassStaticBlockBody,.word [125]]
  | staticBody : Form .ClassStaticBlockBody [.call .ClassStaticBlockStatementList]
  | staticListSkip : Form .ClassStaticBlockStatementList []
  | staticListTake : Form .ClassStaticBlockStatementList [.call .StatementList]

variable {source : Config} {params : List Argument} {ts : Stream} {nt : NT}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem shape (symbol : nt ∈ symbols) (d : Parse source nt params ts) :
    Form nt ((root d).children.map slot) := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change Form nt (sub.forest.map slot)
    generalize _ ++ [] = stream at sub
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at symbol
    rcases symbol with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first
      | change _ ∈ rulesClassDeclaration at rule
      | change _ ∈ rulesClassExpression at rule
      | change _ ∈ rulesClassTail at rule
      | change _ ∈ rulesClassHeritage at rule
      | change _ ∈ rulesClassBody at rule
      | change _ ∈ rulesClassElementList at rule
      | change _ ∈ rulesClassElement at rule
      | change _ ∈ rulesFieldDefinition at rule
      | change _ ∈ rulesClassElementName at rule
      | change _ ∈ rulesClassStaticBlock at rule
      | change _ ∈ rulesClassStaticBlockBody at rule
      | change _ ∈ rulesClassStaticBlockStatementList at rule
      simp only [rulesClassDeclaration,rulesClassExpression,rulesClassTail,
        rulesClassHeritage,rulesClassBody,rulesClassElementList,
        rulesClassElement,rulesFieldDefinition,rulesClassElementName,
        rulesClassStaticBlock,rulesClassStaticBlockBody,rulesClassStaticBlockStatementList,List.mem_cons,List.not_mem_nil,or_false] at rule
    · rcases rule with rfl|rfl
      · cases sub with
        | word h0 next1 =>
          cases next1 with
          | call _ _ _ _ next2 =>
            cases next2 with
            | call _ _ _ _ next3 =>
              cases next3
              simp [Derivation.forest,slot,spelling,h0]
              exact .decl
      · cases sub with
        | word h0 next1 =>
          cases next1 with
          | call _ _ _ _ next2 =>
            cases next2
            simp [Derivation.forest,slot,spelling,h0]
            exact .anon
    · subst_vars
      cases sub with
      | word h0 next1 =>
        cases next1 with
        | skip next2 =>
          cases next2 with
          | call _ _ _ _ next3 =>
            cases next3
            simp [Derivation.forest,slot,spelling,h0]
            exact .expressionSkip
        | take next2 =>
          cases next2 with
          | call _ _ _ _ next3 =>
            cases next3 with
            | call _ _ _ _ next4 =>
              cases next4
              simp [Derivation.forest,slot,spelling,h0]
              exact .expressionTake
    · subst_vars
      cases sub with
      | skip next1 =>
        cases next1 with
        | word h1 next2 =>
          cases next2 with
          | skip next3 =>
            cases next3 with
            | word h3 next4 =>
              cases next4
              simp [Derivation.forest,slot,spelling,h1,h3]
              exact .tailSkipSkip
          | take next3 =>
            cases next3 with
            | call _ _ _ _ next4 =>
              cases next4 with
              | word h4 next5 =>
                cases next5
                simp [Derivation.forest,slot,spelling,h1,h4]
                exact .tailSkipTake
      | take next1 =>
        cases next1 with
        | call _ _ _ _ next2 =>
          cases next2 with
          | word h2 next3 =>
            cases next3 with
            | skip next4 =>
              cases next4 with
              | word h4 next5 =>
                cases next5
                simp [Derivation.forest,slot,spelling,h2,h4]
                exact .tailTakeSkip
            | take next4 =>
              cases next4 with
              | call _ _ _ _ next5 =>
                cases next5 with
                | word h5 next6 =>
                  cases next6
                  simp [Derivation.forest,slot,spelling,h2,h5]
                  exact .tailTakeTake
    · subst_vars
      cases sub with
      | word h0 next1 =>
        cases next1 with
        | call _ _ _ _ next2 =>
          cases next2
          simp [Derivation.forest,slot,spelling,h0]
          exact .heritage
    · subst_vars
      cases sub with
      | call _ _ _ _ next1 =>
        cases next1
        exact .body
    · rcases rule with rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .one
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1 with
          | call _ _ _ _ next2 =>
            cases next2
            exact .more
    · rcases rule with rfl|rfl|rfl|rfl|rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .method
      · cases sub with
        | word h0 next1 =>
          cases next1 with
          | call _ _ _ _ next2 =>
            cases next2
            simp [Derivation.forest,slot,spelling,h0]
            exact .staticMethod
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1 with
          | word h1 next2 =>
            cases next2
            simp [Derivation.forest,slot,spelling,h1]
            exact .field
      · cases sub with
        | word h0 next1 =>
          cases next1 with
          | call _ _ _ _ next2 =>
            cases next2 with
            | word h2 next3 =>
              cases next3
              simp [Derivation.forest,slot,spelling,h0,h2]
              exact .staticField
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .block
      · cases sub with
        | word h0 next1 =>
          cases next1
          simp [Derivation.forest,slot,spelling,h0]
          exact .empty
    · subst_vars
      cases sub with
      | call _ _ _ _ next1 =>
        cases next1 with
        | skip next2 =>
          cases next2
          exact .fieldDefSkip
        | take next2 =>
          cases next2 with
          | call _ _ _ _ next3 =>
            cases next3
            exact .fieldDefTake
    · rcases rule with rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .publicKey
      · cases sub with
        | token _ next1 =>
          cases next1
          exact .privateKey
    · subst_vars
      cases sub with
      | word h0 next1 =>
        cases next1 with
        | word h1 next2 =>
          cases next2 with
          | call _ _ _ _ next3 =>
            cases next3 with
            | word h3 next4 =>
              cases next4
              simp [Derivation.forest,slot,spelling,h0,h1,h3]
              exact .staticBlock
    · subst_vars
      cases sub with
      | call _ _ _ _ next1 =>
        cases next1
        exact .staticBody
    · subst_vars
      cases sub with
      | skip next1 =>
        cases next1
        exact .staticListSkip
      | take next1 =>
        cases next1 with
        | call _ _ _ _ next2 =>
          cases next2
          exact .staticListTake


theorem anonymous_default (d : Parse source .ClassDeclaration params ts)
    (anonymous : (root d).children.length = 2) :
    bindArgs source (fun _ => false) params .Default = true := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    change sub.forest.length = 2 at anonymous
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesClassDeclaration at rule
    simp only [rulesClassDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · cases sub with
      | word _ sub =>
        cases sub with
        | call _ _ _ _ sub =>
          cases sub with
          | call _ _ _ _ sub =>
            cases sub
            simp [Derivation.forest] at anonymous
    · exact enabled .Default true (List.mem_cons_self ..)

end Ecma262.Runtime.ClassAudit

module

public import Ecma262.Runtime.LoopAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open Grammar LoopAudit

def symbols : List NT := [.ObjectLiteral,.PropertyDefinitionList,.PropertyDefinition,
  .PropertyName,.LiteralPropertyName,.ComputedPropertyName,.CoverInitializedName]

/-- Direct grammar forms, preserving punctuation, terminal spellings and
the difference between an identifier expression and an identifier name. -/
inductive Form : NT → List Slot → Prop
  | empty : Form .ObjectLiteral [.word [123],.word [125]]
  | object : Form .ObjectLiteral [.word [123],.call .PropertyDefinitionList,.word [125]]
  | comma : Form .ObjectLiteral [.word [123],.call .PropertyDefinitionList,.word [44],.word [125]]
  | single : Form .PropertyDefinitionList [.call .PropertyDefinition]
  | snoc : Form .PropertyDefinitionList
      [.call .PropertyDefinitionList,.word [44],.call .PropertyDefinition]
  | shorthand : Form .PropertyDefinition [.call .IdentifierReference]
  | cover : Form .PropertyDefinition [.call .CoverInitializedName]
  | pair : Form .PropertyDefinition [.call .PropertyName,.word [58],.call .AssignmentExpression]
  | method : Form .PropertyDefinition [.call .MethodDefinition]
  | spread : Form .PropertyDefinition [.word [46,46,46],.call .AssignmentExpression]
  | literal : Form .PropertyName [.call .LiteralPropertyName]
  | computed : Form .PropertyName [.call .ComputedPropertyName]
  | identifier : Form .LiteralPropertyName [.call .IdentifierName]
  | string : Form .LiteralPropertyName [.call .StringLiteral]
  | numeric : Form .LiteralPropertyName [.call .NumericLiteral]
  | bracket : Form .ComputedPropertyName [.word [91],.call .AssignmentExpression,.word [93]]
  | initialized : Form .CoverInitializedName [.call .IdentifierReference,.call .Initializer]

variable {source : Config} {params : List Argument} {ts : Stream} {nt : NT}
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem shape (symbol : nt ∈ symbols) (d : Parse source nt params ts) :
    Form nt ((root d).children.map slot) := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change Form nt (sub.forest.map slot)
    generalize _ ++ [] = stream at sub
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at symbol
    rcases symbol with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first
      | change _ ∈ rulesObjectLiteral at rule
      | change _ ∈ rulesPropertyDefinitionList at rule
      | change _ ∈ rulesPropertyDefinition at rule
      | change _ ∈ rulesPropertyName at rule
      | change _ ∈ rulesLiteralPropertyName at rule
      | change _ ∈ rulesComputedPropertyName at rule
      | change _ ∈ rulesCoverInitializedName at rule
      simp only [rulesObjectLiteral,rulesPropertyDefinitionList,rulesPropertyDefinition,
        rulesPropertyName,rulesLiteralPropertyName,rulesComputedPropertyName,
        rulesCoverInitializedName,List.mem_cons,List.not_mem_nil,or_false] at rule
    · rcases rule with rfl|rfl
      · cases sub with
        | word left next =>
          cases next with
          | word right last =>
            cases last
            simp [Derivation.forest,slot,spelling,left,right]
            exact .empty
      · cases sub with
        | word left next =>
          cases next with
          | call _ _ _ _ more =>
            cases more with
            | skip right =>
              cases right with
              | word rp last =>
                cases last
                simp [Derivation.forest,slot,spelling,left,rp]
                exact .object
            | take comma =>
              cases comma with
              | word sep right =>
                cases right with
                | word rp last =>
                  cases last
                  simp [Derivation.forest,slot,spelling,left,sep,rp]
                  exact .comma
    · rcases rule with rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .single
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1 with
          | word h1 next2 =>
            cases next2 with
            | call _ _ _ _ next3 =>
              cases next3
              simp [Derivation.forest,slot,spelling,h1]
              exact .snoc
    · rcases rule with rfl|rfl|rfl|rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .shorthand
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .cover
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1 with
          | word h1 next2 =>
            cases next2 with
            | call _ _ _ _ next3 =>
              cases next3
              simp [Derivation.forest,slot,spelling,h1]
              exact .pair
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
            exact .spread
    · rcases rule with rfl|rfl
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .literal
      · cases sub with
        | call _ _ _ _ next1 =>
          cases next1
          exact .computed
    · rcases rule with rfl|rfl|rfl
      · cases sub with
        | token _ next1 =>
          cases next1
          exact .identifier
      · cases sub with
        | token _ next1 =>
          cases next1
          exact .string
      · cases sub with
        | token _ next1 =>
          cases next1
          exact .numeric
    · cases rule
      cases sub with
      | word h0 next1 =>
        cases next1 with
        | call _ _ _ _ next2 =>
          cases next2 with
          | word h2 next3 =>
            cases next3
            simp [Derivation.forest,slot,spelling,h0,h2]
            exact .bracket
    · cases rule
      cases sub with
      | call _ _ _ _ next1 =>
        cases next1 with
        | call _ _ _ _ next2 =>
          cases next2
          exact .initialized

end Ecma262.Runtime.ObjectLiteralAudit

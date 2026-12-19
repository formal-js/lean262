module

public import Ecma262.Runtime.ObjectLiteralAudit.Fresh

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open Grammar ScriptSyntax LiteralObjects
open LiteralObjects.Names (Aligned duplicate_agreement)
open LoopAudit (Slot slot compile pieces)
open JSON.LiteralEvaluation (read_operand)
open ReferenceRecords (run)

variable {r : Realm} {cfg source : Config} {opts : Options} {tail : Bool}
    {ts : Stream} {params : List Argument} {ps : List Piece} {path : List Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Only the translation of the nonterminal list child supplies the
source of each definition. Each SourceList entry records its syntactic
form and decoded key, independently of the duplicate test. -/
def Origins (r : Realm) (nodes : List Node) (ps : List Piece) : Prop :=
  ∀ {n items}, nodes[1]? = some n → ps[1]? = some (listPart items) → SourceList r n items

theorem Inputs.length (ok : Inputs slots ps) : slots.length = ps.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem sources (d : Parse source .ObjectLiteral params ts) :
    propertyDefinitionNodes (root d) =
      ((root d).children[1]?).toList.flatMap propertyDefinitionNodes ∧
    ((root d).children.length = 2 → propertyDefinitionNodes (root d) = []) := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change propertyDefinitionNodes (.production .ObjectLiteral _ _ sub.forest) =
        (sub.forest[1]?).toList.flatMap propertyDefinitionNodes ∧
      (sub.forest.length = 2 →
        propertyDefinitionNodes (.production .ObjectLiteral _ _ sub.forest) = [])
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesObjectLiteral at rule
    simp only [rulesObjectLiteral,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · cases sub with
      | word _ next =>
        cases next with
        | word _ done =>
          cases done
          exact ⟨rfl,fun _ => rfl⟩
    · cases sub with
      | word _ next =>
        cases next with
        | call _ _ _ _ more =>
          cases more with
          | skip next =>
            cases next with
            | word _ done =>
              cases done
              exact ⟨rfl,fun h => nomatch h⟩
          | take next =>
            cases next with
            | word _ last =>
              cases last with
              | word _ done =>
                cases done
                exact ⟨rfl,fun h => nomatch h⟩

theorem object_compiled (d : Parse source .ObjectLiteral params ts)
    (children : pieces r opts .ObjectLiteral (root d).children path cfg tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) (origins : Origins r (root d).children ps) :
    ∃ items, Aligned (propertyDefinitionNodes (root d)) items ∧
      Build .ObjectLiteral ps (result items) ∧
      compile r opts (root d) path cfg tail = result items := by
  have count : (root d).children.length = ps.length := by simpa using types.length
  obtain ⟨_,proof,eq⟩ := parsed (by decide) d children types
  have link {items} (atOne : ps[1]? = some (listPart items)) :
      Aligned (propertyDefinitionNodes (root d)) items := by
    have size : 1 < (root d).children.length := by
      rw [count]
      exact List.getElem?_eq_some_iff.mp atOne |>.choose
    have located := List.getElem?_eq_getElem size
    rw [(sources d).1,located,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    exact (origins located atOne).correct
  cases proof with
  | empty =>
    refine ⟨[],?_,.empty,eq⟩
    rw [(sources d).2 count]
    exact .nil
  | object => exact ⟨_,link rfl,.object,eq⟩
  | comma => exact ⟨_,link rfl,.comma,eq⟩


/-- Generated grammar through both early-error and compiler paths to
finite execution with ecmaDispatch. The JSON exception here concerns the
local duplicate-prototype rule. Actual ParseJSON values use evalObject. -/
theorem ecma (d : Parse source .ObjectLiteral params ts)
    (children : pieces r opts .ObjectLiteral (root d).children path cfg tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) (origins : Origins r (root d).children ps)
    (initialRealm : Realm) (host : Host) (policy : Option Sort.Policy) :
    let dispatch := ecmaDispatch initialRealm opts host policy
    ∃ items, Build .ObjectLiteral ps (result items) ∧
      ExpressionErrors.checkObjectLiteral true (root d) = .ok () ∧
      (ExpressionErrors.checkObjectLiteral false (root d) =
        if duplicateProto items false then .error .syntaxError else .ok ()) ∧
      (duplicateProto items false = true →
        compile r opts (root d) path cfg tail = .error .syntaxError) ∧
      (duplicateProto items false = false →
        ∃ x : Syntax.Expr, compile r opts (root d) path cfg tail = .ok (.expr x) ∧
          ∀ h final out, Runs dispatch h (evalValue r (x.eval r)) final out ↔
            execution dispatch r (items.map (IR.Property.denote r)) false h final out) := by
  intro dispatch
  obtain ⟨items,alignment,build,eq⟩ := object_compiled d children types origins
  refine ⟨items,build,rfl,duplicate_agreement alignment false,?_,?_⟩
  · intro bad
    rw [eq,result,bad]
    rfl
  · intro good
    refine ⟨{code := .object items false},?_,?_⟩
    · rw [eq,result,good]
      rfl
    · intro h final out
      change Runs dispatch h (evalValue r (JSON.LiteralEvaluation.operand
        (objectLiteral r (IR.Property.denoteAll r items) false))) final out ↔ _
      rw [read_operand,IR.Property.denoteAll_eq]
      change run dispatch _ _ _ _ ↔ _
      rw [run_objectLiteral]

theorem json_execution (δ : Dispatch) (r : Realm) (fields : List (JSString × Program Value)) :
    run δ (JSON.evalObject r fields) =
      execution δ r (fields.map JSON.LiteralEvaluation.member) true := by
  rw [JSON.LiteralEvaluation.object_eq,run_objectLiteral]

end Ecma262.Runtime.ObjectLiteralAudit

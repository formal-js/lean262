module

public import Ecma262.Grammar.ClassEarlyAuditConstructor
public import Ecma262.Grammar.ClassEarlyAuditElements

@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {x tail body : Node}

/-- Structural characterization of a single ClassElement, also covering
the semicolon production. The declarations and statement list in a static
block must be recoverable. An invalid local declaration query cannot
establish block validity. -/
def ElementOK (x : Node) : Prop :=
  match child x .ClassStaticBlock with
  | some block => ∃ code stmts, child block .ClassStaticBlockBody = some code ∧
      child code .ClassStaticBlockStatementList = some stmts ∧ BlockOK stmts
  | none =>
    match child x .MethodDefinition with
    | some method => MethodOK x method
    | none =>
      KeyOK x ∧ ∀ field, child x .FieldDefinition = some field →
        named x constructorName = false ∧
        ∀ init, child field .Initializer = some init → InitializerOK init

theorem element_iff (x : Node) : validClassElement x = true ↔ ElementOK x := by
  unfold ElementOK
  cases site : child x .ClassStaticBlock with
  | some block =>
    cases code : child block .ClassStaticBlockBody with
    | none => simp [validClassElement,site,code,Id.run,pure]
    | some b =>
      cases list : child b .ClassStaticBlockStatementList with
      | none => simp [validClassElement,site,code,validClassStaticBlockBody,list,Id.run,pure]
      | some stmts =>
        rw [block_iff site code list]
        simp [code,list]
  | none =>
    cases m : child x .MethodDefinition with
    | some fn => exact method_iff site m
    | none =>
      cases f : child x .FieldDefinition with
      | some field =>
        rw [field_iff site m f]
        simp
      | none =>
        simp only [validClassElement,site,m,f,Id.run,pure,reduceCtorEq,false_implies,
          implies_true,and_true,KeyOK]
        cases p : privateToken x with
        | none => simp
        | some token =>
          simp only [Option.some.injEq,forall_eq']
          cases dec : identifierStringValue token with
          | none => simp
          | some name =>
            simp only [Option.some.injEq,exists_eq_left',beq_iff_eq]
            by_cases eq : name = privateConstructor <;> simp [eq]

/-- No rendering choices are needed for the raw constructor-count test.
The rendered version below works for *every* rendering, without claiming
that a decoded key of 2^53 or more UTF-16 units has a StringValue. -/
structure Rules (tail body : Node) : Prop where
  constructors : (prototypeKeys body).countP (hasText · constructorName) ≤ 1
  duplicate : Paired (privateBoundIdentifiers body) (bindings body)
  members : ∀ x ∈ classElements body, ElementOK x
  base : child tail .ClassHeritage = none →
    ∀ x ∈ classElements body, classElementKind x = .constructorMethod →
      classHasDirectSuper x = false

theorem Rules.rendered (h : Rules tail body) {choice : NumericText.Choice} {names : List JSString}
    (renders : PrototypePropertyNameList choice body names) : names.count constructorName ≤ 1 := by
  rw [← count_constructor renders]
  exact h.constructors

theorem rules_iff (found : child tail .ClassBody = some body) :
    validClassTail tail = true ↔ Rules tail body := by
  have kind : body.symbol = some .ClassBody :=
    beq_iff_eq.mp (List.find?_some (p := fun x : Node => x.symbol == some .ClassBody) found)
  rw [tail_iff found]
  simp only [validClassBody,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    element_iff,bindings_iff]
  rw [← show privateBoundIdentifiers body =
    ((classElements body).filterMap privateBinding).map Binding.name from bound_names kind]
  exact ⟨fun ⟨⟨⟨one,paired⟩,mem⟩,base⟩ => ⟨one,paired,mem,base⟩,
    fun h => ⟨⟨⟨h.constructors,h.duplicate⟩,h.members⟩,h.base⟩⟩

end Ecma262.Grammar.ClassEarlyAudit

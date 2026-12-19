module

public import Ecma262.Grammar.ClassEarlyAuditArguments

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {x body field block stmts : Node}

/-- The class-specific checks of a field initializer. These concern
SuperCall (including in arrows), not SuperProperty. There is no separate
Contains `await` prohibition in the field rules at draft lines 24991–25000. -/
def InitializerOK (x : Node) : Prop :=
  ¬Ref x ∧ containsNonterminal x .SuperCall = false

def KeyOK (x : Node) : Prop :=
  (∀ token, privateToken x = some token →
    ∃ s, identifierStringValue token = some s ∧ s ≠ privateConstructor) ∧
  (isStatic x = true → named x prototypeName = false)

private theorem init_iff (x : Node) :
    (!containsArguments x && !containsNonterminal x .SuperCall) = true ↔ InitializerOK x := by
  simp [InitializerOK,← arguments_iff]

theorem field_iff (regular : child x .ClassStaticBlock = none)
    (nofn : child x .MethodDefinition = none) (found : child x .FieldDefinition = some field) :
    validClassElement x = true ↔
      KeyOK x ∧ named x constructorName = false ∧
      ∀ init, child field .Initializer = some init → InitializerOK init := by
  have after (k : Bool) :
      ((if k then false else
        match child field .Initializer with
        | some v => !containsArguments v && !containsNonterminal v .SuperCall
        | _ => true) = true) ↔
        k = false ∧ ∀ v, child field .Initializer = some v → InitializerOK v := by
    cases k <;> cases child field .Initializer <;> simp [← init_iff]
  rw [← after]
  simp only [validClassElement,regular,nofn,found,KeyOK,Id.run,pure]
  cases priv : privateToken x with
  | none =>
    cases isStatic x <;> cases named x prototypeName <;> cases named x constructorName <;> cases child field .Initializer <;> simp
  | some t =>
    simp only [Option.some.injEq,forall_eq']
    cases dec : identifierStringValue t with
    | none => simp
    | some name =>
      simp only [Option.some.injEq,exists_eq_left',beq_iff_eq]
      by_cases eq : name = privateConstructor
      · simp [eq]
      · cases isStatic x <;> cases named x prototypeName <;> cases named x constructorName <;> cases child field .Initializer <;> simp [eq]

def MethodOK (x method : Node) : Prop :=
  KeyOK x ∧
  (isStatic x = false → named x constructorName = true → specialMethod method = false) ∧
  (classHasDirectSuper method = true → isStatic x = false ∧ named x constructorName = true)

/-- A method's own early error restricts direct super calls to a
non-static constructor. The additional heritage check is on ClassTail. -/
theorem method_iff (regular : child x .ClassStaticBlock = none)
    (found : child x .MethodDefinition = some method) :
    validClassElement x = true ↔ MethodOK x method := by
  simp only [validClassElement,regular,found,MethodOK,KeyOK,Id.run,pure]
  have main (a b c d e : Bool) :
      (if a && b then false else if !a && c then !d else !e) = true ↔
        (a = true → b = false) ∧ (a = false → c = true → d = false) ∧
        (e = true → a = false ∧ c = true) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  cases priv : privateToken x with
  | none =>
    simp only [reduceCtorEq,false_implies,implies_true,true_and]
    exact main _ _ _ _ _
  | some t =>
    simp only [Option.some.injEq,forall_eq']
    cases dec : identifierStringValue t with
    | none => simp
    | some name =>
      simp only [Option.some.injEq,exists_eq_left',beq_iff_eq]
      by_cases eq : name = privateConstructor
      · simp [eq]
      · simp only [eq,ite_false,ne_eq,not_false_eq_true,true_and]
        exact main _ _ _ _ _

def BlockOK (stmts : Node) : Prop :=
  (∃ lex vars, lexicallyDeclaredNames stmts = .ok lex ∧ varDeclaredNames stmts = .ok vars ∧
      lex.Nodup ∧ ∀ s ∈ lex, s ∉ vars) ∧
  containsDuplicateLabels stmts [] = false ∧
  containsUndefinedBreakTarget stmts [] = false ∧
  containsUndefinedContinueTarget stmts [] [] = false ∧
  InitializerOK stmts ∧ containsSymbol stmts (.terminal "await") = false

/-- Exactly the eight ClassStaticBlockBody local early-error tests, with
a fresh scope for all three label queries. Empty and nonempty statement
lists are treated uniformly. Other early errors (for example, a bare
break outside a switch or iteration) belong to validStatements. -/
theorem static_iff (found : child body .ClassStaticBlockStatementList = some stmts) :
    validClassStaticBlockBody body = true ↔ BlockOK stmts := by
  unfold validClassStaticBlockBody BlockOK InitializerOK
  cases a : lexicallyDeclaredNames stmts <;> cases b : varDeclaredNames stmts <;>
    simp [found,a,b,Id.run,pure,← arguments_iff,List.any_eq_false,and_assoc]

theorem block_iff (site : child x .ClassStaticBlock = some block)
    (code : child block .ClassStaticBlockBody = some body)
    (found : child body .ClassStaticBlockStatementList = some stmts) :
    validClassElement x = true ↔ BlockOK stmts := by
  rw [← static_iff found]
  simp only [validClassElement,site,code]
  rfl

end Ecma262.Grammar.ClassEarlyAudit

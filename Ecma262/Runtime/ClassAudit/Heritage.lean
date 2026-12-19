module

public import Ecma262.Runtime.ClassAudit.Scopes

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ClassDefinition ReferenceRecords

def parentsFromPrototype (ctor : ObjectId) : Value → Effect Parents
  | .null => success ⟨none,ctor⟩
  | .object parent => success ⟨some parent,ctor⟩
  | _ => ReferenceRecords.failure .typeError

def fromSuper (δ : Dispatch) (r : Realm) : Value → Effect Parents
  | .null => success ⟨none,r.functionProto⟩
  | .object ctor =>
    followed (slot Cell.constructor (.object ctor)) fun valid =>
      if valid then followed (method δ ctor (.get (key "prototype") (.object ctor)))
        (parentsFromPrototype ctor)
      else ReferenceRecords.failure .typeError
  | _ => ReferenceRecords.failure .typeError

def heritage (δ : Dispatch) (r : Realm) (env : EnvId) : Option Evaluation → Effect Parents
  | none => success ⟨some r.objectProto,r.functionProto⟩
  | some expr =>
    followed (lexical env (run δ expr)) fun ref =>
      followed (valueOf δ r ref) (fromSuper δ r)

variable {δ : Dispatch} {r : Realm} {env : EnvId}

theorem run_super (v : Value) :
    run δ (superclassParents r v) = fromSuper δ r v := by
  cases v <;> first | exact run_done _ | exact run_raise _ | skip
  rename_i ctor
  simp only [superclassParents,fromSuper,Bind.bind,run_bind,run_constructor]
  congr 1
  funext valid
  cases valid
  · exact run_raise _
  simp only [Runtime.get,ite_true,run_bind,run_invoke]
  congr 1
  funext proto
  cases proto <;> first | exact run_done _ | exact run_raise _

/-- The saved lexical scope is restored even if heritage evaluation
throws, and *before* GetValue on success. A missing heritage and an
explicit null heritage give different parents. -/
theorem run_parents (base : Option Evaluation) :
    run δ (evaluateParents r env base) = heritage δ r env base := by
  cases base with
  | none => exact run_done _
  | some expr =>
    simp only [evaluateParents,heritage,Bind.bind,run_bind,run_lexical,run_value,run_super]

end Ecma262.Runtime.ClassAudit

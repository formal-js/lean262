import Ecma262.Runtime.IR.Statement
import Ecma262.Runtime.ClassDefinition
import Checks.Classes

namespace Checks.ClassDefinition
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ClassDefinition

variable {δ : Dispatch} {h h₁ : Heap} {r : Realm} {ctx : ExecutionContext}
    {fn home proto : ObjectId} {tree : OrdinaryFunctionSyntax} {cell : Cell}
    {name : PrivateName} {keyName : Key}

theorem getter_then_setter (g s : ObjectId) (rest : Methods) :
    addMethod name (.accessor none (some s)) ((name,.accessor (some g) none) :: rest) =
      some ((name,.accessor (some g) (some s)) :: rest) := by simp [addMethod]

theorem setter_then_getter (g s : ObjectId) (rest : Methods) :
    addMethod name (.accessor (some g) none) ((name,.accessor none (some s)) :: rest) =
      some ((name,.accessor (some g) (some s)) :: rest) := by simp [addMethod]

theorem preserve_position (g s : ObjectId) (rest : Methods) (p : PrivateName)
    (method : PrivateMethod) (distinct : p ≠ name) :
    addMethod name (.accessor (some g) none) ((p,method) :: (name,.accessor none (some s)) :: rest)
      = some ((p,method) :: (name,.accessor (some g) (some s)) :: rest) := by
  simp [addMethod,distinct]

theorem duplicate_method_fails (v : Value) :
    addMethod name (.method v) [(name,.method v)] = none := by simp [addMethod]

theorem preserve_static_order (first last instanceField : ClassFieldDefinition)
    (block : ClassStaticBlockDefinition) :
    (do
      let s ← Elements.add {} true (.field first)
      let s ← s.add false (.field instanceField)
      let s ← s.add true (.block block)
      s.add true (.field last)) =
      some {instanceFields := [instanceField],
            staticElements := [.field first,.block block,.field last]} := rfl

theorem empty_element :
    classElementEvaluation .empty home = .done .empty := rfl

theorem failed_computed_name (e : Abrupt) (kind : MethodKind) (init : Option Grammar.Node)
    (path : List Nat) :
    classElementEvaluation (.method tree (.property ⟨true,.fail e⟩) kind) home = .fail e ∧
    classElementEvaluation (.generatorMethod tree (.property ⟨true,.fail e⟩)) home = .fail e ∧
    classElementEvaluation (.field (.property ⟨true,.fail e⟩) init path) home = .fail e := by
  cases kind <;> exact ⟨rfl,rfl,rfl⟩

/-- Metadata is already visible when the first static field runs. An
abrupt initializer retains its effects and skips every remaining item. -/
theorem static_failure (methods : Methods) (fields : List ClassFieldDefinition)
    (first : ClassFieldDefinition) (rest : List StaticElement) (e : Abrupt)
    (live : h.objects fn = some cell)
    (failure : Runs δ (h.set fn {cell with privateMethods := methods, fields})
      (defineField r fn first) h₁ (.error e)) :
    Runs δ h (initializeElements r fn {
      instanceMethods := methods, instanceFields := fields,
      staticElements := .field first :: rest}) h₁ (.error e) := by
  refine .step (.read live) (.step (.write live) ?_)
  simp only [Program.bind]
  apply Runs.bind_normal
  · exact .done
  apply Runs.bind_abrupt
  apply Runs.bind_abrupt
  exact Runs.bind_abrupt failure

theorem default_parents (env : EnvId) :
    evaluateParents r env none = .done ⟨some r.objectProto,r.functionProto⟩ := rfl

theorem extends_null :
    superclassParents r .null = .done ⟨none,r.functionProto⟩ := rfl

theorem extends_non_constructor (live : h.objects fn = some cell) (no : cell.constructor = false) :
    Runs δ h (superclassParents r (.object fn)) h (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,no]
  exact .done

theorem extends_bad_prototype (live : h.objects fn = some cell) (yes : cell.constructor = true)
    (invalid : Executes δ h (.invoke fn (.get (key "prototype") (.object fn))) h₁ (.ok .undefined)) :
    Runs δ h (superclassParents r (.object fn)) h₁ (.error (.fault .typeError)) := by
  refine .step (.read live) ?_
  simp only [Program.bind,yes]
  exact .step invalid .done

theorem extends_object (live : h.objects fn = some cell) (yes : cell.constructor = true)
    (valid : Executes δ h (.invoke fn (.get (key "prototype") (.object fn))) h₁ (.ok (.object proto))) :
    Runs δ h (superclassParents r (.object fn)) h₁ (.ok ⟨some proto,fn⟩) := by
  refine .step (.read live) ?_
  simp only [Program.bind,yes]
  exact .step valid .done

theorem default_ctor_source (live : h.objects fn = some cell)
    (defaultCtor : cell.flavor = .builtin .defaultClassConstructor) (source : Grammar.Source) :
    Runs δ h (setSourceText fn source)
      (h.set fn {cell with builtinSourceText := some source}) (.ok ()) := by
  refine .step (.read live) ?_
  simp only [Program.bind,defaultCtor]
  exact .step (.write live) .done

theorem explicit_ctor_source (live : h.objects fn = some cell)
    (explicitCtor : cell.flavor = .function slots) (source : Grammar.Source) :
    Runs δ h (setSourceText fn source)
      (h.set fn {cell with flavor := .function {slots with sourceText := source}}) (.ok ()) := by
  refine .step (.read live) ?_
  simp only [Program.bind,explicitCtor]
  exact .step (.write live) .done

theorem restore_private_scope (env : PrivateEnv) (p : Program α) (result : Outcome α)
    (frames : h.contexts = ctx :: rest) (after : ExecutionContext)
    (run : Runs δ {h with contexts := {ctx with privateEnv := some env} :: rest} p
      {h₁ with contexts := after :: resumed} result) :
    Runs δ h (withPrivateEnvironment env p)
      {h₁ with contexts := {after with privateEnv := ctx.privateEnv} :: resumed} result := by
  refine .step .contexts ?_
  simp only [Program.bind,frames,List.head?_cons]
  refine .step .resolve (.step .contexts ?_)
  simp only [Program.bind,frames]
  refine .step .replaceTop ?_
  simp only [frames,List.tail_cons]
  apply Runs.bind_normal run.capture
  exact .step .contexts (.step .replaceTop .done)

theorem restore_heritage (env : EnvId) (e : Abrupt) (frames : h.contexts = ctx :: rest) :
    Runs δ h (evaluateParents r env (some (.fail e))) h (.error e) := by
  refine .step .contexts ?_
  simp only [Program.bind,frames,List.head?_cons]
  refine .step .resolve (.step .contexts ?_)
  simp only [Program.bind,frames]
  refine .step .replaceTop (.step .contexts ?_)
  simp only [Program.bind,beq_self_eq_true]
  refine .step .replaceTop ?_
  simp only [frames,List.tail_cons]
  rw [← frames]
  exact .done

def sample (tree : OrdinaryFunctionSyntax) : ClassSyntax :=
  ⟨[],none,
    [⟨Classes.getX,.method tree (.privateIdentifier Classes.xName) .getter⟩,
     ⟨Classes.setX,.method tree (.privateIdentifier Classes.xName) .setter⟩],{}⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem accessor_one_allocation (outer : PrivateEnv) :
    Runs δ h (privateScope (some outer) (sample tree))
      {h with nextPrivateName := h.nextPrivateName + 1}
      (.ok (.scope outer [⟨h.nextPrivateName, Classes.xName⟩])) := by
  exact .step .newPrivateName .done

theorem anonymous_inference (r : Realm) (source : Grammar.Source) (es : List IR.ClassElement)
    (flags : SourceFlags) :
    (classExpression source none es flags none).named r =
      some (fun k => classExpressionEvaluation (IR.classSyntax r source none es flags) none (some k)) :=
  classExpression_named ..

theorem named_binding (r : Realm) (source : Grammar.Source) (h : Option IR.Code)
    (es : List IR.ClassElement) (flags : SourceFlags) (id : JSString) :
    (classExpression source h es flags (some id)).named r = none :=
  classExpression_named ..

end Checks.ClassDefinition

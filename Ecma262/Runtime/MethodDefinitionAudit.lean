module

public import Ecma262.Runtime.MethodDefinitionAudit.Strict
public import Ecma262.Runtime.MethodDefinitionAudit.Placement
public import Ecma262.Runtime.MethodDefinitionAudit.Closure
public import Ecma262.Runtime.ParameterAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (compile)
open ParameterAudit (Metadata)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {k : Kind} {node core : Node} {p : Parts} {cfg : Config}
    {path : List Nat} {ctx : ExecutionContext} {env : EnvId} {ps : List Parameter}
    {r : Realm} {opts : Options} {name : IR.MethodKey} {program : ScriptBody}
    {ts : Stream} {ρ : Env} {tail : Bool}

/-- Child obligations only. The key is outside the new strictness and
function scopes. The name list compares the code compiler with the
independent LexicallyDeclaredNames operation, including destructuring. -/
structure Inputs (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (k : Kind) (p : Parts) (name : IR.MethodKey) (program : ScriptBody) : Prop where
  key : compile r opts p.key (2::path) cfg false = .ok (ClassAudit.keyPart name)
  params : ParameterAudit.inputs r opts (p.inner cfg k) (0::path) (p.params k)
  body : compile r opts (p.code k) (1::path) (p.inner cfg k)
    (Tail.functionRoot (p.inner cfg k).strict (p.code k)) = .ok (.body program)
  lexical : lexicallyDeclaredNames (p.code k) = .ok (program.lexical.map LexicalName.name)
  labels : validLabelsFor (p.inner cfg k) (p.code k) = true
  clean : (program.freeBreak || program.freeContinue || !program.namesValid) = false

theorem getter_empty (shape : Layout .getter core p)
    (facts : Metadata Kind.getter.parameterTag p.formal ps) : ps = [] := by
  cases shape
  have eq := facts.shape
  change [] = ps.map ParameterAudit.counts at eq
  exact List.map_eq_nil_iff.mp eq.symm

private theorem allowed_getter (shape : Layout .getter core p)
    (facts : Metadata Kind.getter.parameterTag p.formal ps) : Allowed .getter p ps names := by
  rw [getter_empty shape facts]
  simp [Allowed,Kind.asyncMode,Kind.nested,Kind.standard,simpleParameters,parameterNames]

private theorem unblocked (safe : Allowed k p ps (program.lexical.map LexicalName.name))
    (clean : (program.freeBreak || program.freeContinue || !program.namesValid) = false) :
    blocked k p ps program = false := by
  obtain ⟨simple,_,conflicts,awaited,_⟩ := safe
  have distinct : (parameterNames ps).any (program.lexical.map LexicalName.name).contains = false := by
    simpa [List.any_eq_false] using conflicts
  simp only [Bool.or_eq_false_iff] at clean
  simp [blocked,distinct,clean.1.1,clean.1.2,clean.2]
  exact ⟨simple,awaited⟩

/-- Given only typed inputs for the name, parameter leaves and body, the
definition's own check determines all duplicate, directive and reference
restrictions. In particular acceptance is sufficient to compile the
parameter list and produce the actual ClassMember at the selected site. -/
theorem Definition.checked (d : Definition k node core p) (ops : Operands k p)
    (children : Inputs r opts cfg path k p name program)
    (check : SourceCode.checkFunction cfg core = .ok ()) :
    ∃ ps, Metadata k.parameterTag p.formal ps ∧
      Allowed k p ps (program.lexical.map LexicalName.name) ∧
      compile r opts node path cfg tail =
        .ok (.member (k.member (p.tree cfg k core path) name)) := by
  obtain ⟨ps,compiled⟩ := ops.2.compiles children.params
  have facts := compiled.toMetadata
  obtain ⟨allowed,body⟩ := (d.layout.accepts cfg facts children.lexical).mp check
  have safe : Allowed k p ps (program.lexical.map LexicalName.name) := by
    by_cases actual : k = .getter
    · subst k; exact allowed_getter d.layout facts
    exact allowed actual
  have pars : parameters r opts p k (0::path) (p.inner cfg k) false = .ok (.params ps) := by
    by_cases actual : k = .getter
    · subst k; rw [getter_empty d.layout facts]; rfl
    exact (parameter_success compiled actual).mpr safe.2.1
  refine ⟨ps,facts,safe,d.success ⟨children.key,pars,children.body⟩ children.labels ?_
    (fun _ => unblocked safe children.clean) children.clean⟩
  intro gen
  exact (d.layout.generator_iff cfg.strict gen facts children.lexical).mpr ⟨safe,body gen⟩

theorem Definition.object {property : IR.PropName} (d : Definition k node core p) (ops : Operands k p)
    (children : Inputs r opts cfg (0::path) k p (.property property) program)
    (check : SourceCode.checkFunction cfg core = .ok ())
    (placement : ExpressionErrors.checkPrimary cfg.strict cfg.moduleGoal false
      (.production .PropertyDefinition ts ρ [node]) = .ok ()) :
    let tree := p.tree cfg k core (0::path)
    compile r opts (.production .PropertyDefinition ts ρ [node]) path cfg false =
      .ok (ObjectLiteralAudit.itemPart (k.family.ir tree property)) ∧
    (k.family.ir tree property).denote r = .method (k.family.implementation tree (property.denote r)) ∧
    ∀ home, run δ (k.family.implementation tree (property.denote r) home) =
      ObjectLiteralAudit.methodEffect δ k.family tree (property.denote r) home := by
  obtain ⟨_,_,_,member⟩ := d.checked (tail := false) ops children check
  refine ⟨?_,ObjectLiteralAudit.Kind.ir_denote _ _ _ _,fun _ => run_object _⟩
  rw [object_property member]
  rw [d.object_check] at placement
  have noSuper : p.directSuper k = false := by
    cases test : p.directSuper k
    · rfl
    rw [test] at placement; contradiction
  have hs : hasDirectSuper (p.tree cfg k core (0::path)).params
      (p.tree cfg k core (0::path)).body = false := noSuper
  unfold ObjectLiteralAudit.methodResult
  cases k <;> first | rfl | simp only [Kind.family,Kind.standard,hs,Bool.false_eq_true,ite_false]

theorem Layout.installed_length (shape : Layout k core p)
    (facts : Metadata k.parameterTag p.formal ps)
    (ran : Runs (ecmaDispatch initial options host policy) h
      (ObjectLiteralAudit.create k.family (p.tree cfg k core path) ctx env) final (.ok fn)) :
    ∃ cell slots, final.objects fn = some cell ∧ cell.flavor = .function slots ∧
      slots.params = p.params k ∧
      cell.base.own lengthKey = some ⟨.data (.number (Number.ofInt (ParameterAudit.count ps))) false,
        false,true⟩ := by
  rw [shape.creation] at ran
  exact ParameterAudit.created_length facts.length ran


def classSite (node : Node) (w : Option Stream) (ts : Stream) (ρ : Env) : Node :=
  .production .ClassElement ts ρ (w.toList.map Node.terminal ++ [node])

def sitePath (w : Option Stream) (path : List Nat) : List Nat := w.toList.length :: path

/-- The two ClassElement productions select different paths and home
objects. This is the non-constructor element pass. Constructor selection
instead invokes DefineMethod with an explicit parent (constructor_choice). -/
theorem Definition.classMethod (d : Definition k node core p) (ops : Operands k p)
    {w : Option Stream} (keyword : ∀ word, w = some word → spelling word = [115,116,97,116,105,99])
    (children : Inputs r opts {cfg with strict := true} (sitePath w path) k p name program)
    (check : SourceCode.checkFunction {cfg with strict := true} core = .ok ())
    (notConstructor : classElementKind (classSite node w ts ρ) = .nonConstructorMethod) :
    let tree := p.tree {cfg with strict := true} k core (sitePath w path)
    let element := IR.ClassElement.mk (classSite node w ts ρ) (k.member tree name)
    classElementKind element.node = .nonConstructorMethod ∧
    compile r opts element.node path {cfg with strict := true} false = .ok (.elements [element]) ∧
    ∀ flags proto ctor, ClassAudit.step δ flags proto ctor (element.denote r) =
      followed (effect δ k tree (name.denote r) (if w.isSome then ctor else proto) false)
        (fun answer => ReferenceRecords.success (.ofMethod answer)) := by
  obtain ⟨_,_,_,member⟩ := d.checked (tail := false) ops children check
  refine ⟨notConstructor,?_,?_⟩
  · cases w with
    | none => exact class_element member
    | some w => exact static_element (keyword w rfl) member
  · intro flags proto ctor
    have stat : isStatic (classSite node w ts ρ) = w.isSome := by
      obtain ⟨_,_,_,rfl⟩ := d.production
      cases w with
      | none => rfl
      | some word =>
        change (spelling word == [115,116,97,116,105,99]) = true
        rw [keyword word rfl]; rfl
    unfold ClassAudit.step
    change ClassAudit.element δ (if isStatic (classSite node w ts ρ) = true then ctor else proto) flags
      ((k.member _ name).denote r) = _
    rw [stat,← ClassAudit.run_element]
    exact run_class _ r

end Ecma262.Runtime.MethodDefinitionAudit

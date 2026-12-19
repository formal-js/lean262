module

public import Ecma262.Runtime.ClassAudit.Scopes

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ClassDefinition ReferenceRecords
open ArgumentAudit (followed_assoc followed_done)

variable {δ : Dispatch} {flags : SourceFlags} {home proto ctor : ObjectId}

/-- Class-field initializers are closures. Only the key is evaluated
while collecting class elements, once, with the chosen home object. -/
def field (δ : Dispatch) (home : ObjectId) (keyName : MethodName)
    (body : Option Grammar.Node) (path : List Nat) (flags : SourceFlags) :
    Effect ClassFieldDefinition :=
  followed (run δ keyName.evaluate) fun name =>
    match body with
    | none => success ⟨name,none⟩
    | some code =>
      followed (run δ (classElementClosure home code path flags)) fun fn =>
      followed (run δ (setClassFieldInitializerName fn name)) fun _ =>
      success ⟨name,some fn⟩

theorem run_field (name : MethodName) (body : Option Grammar.Node) (path : List Nat) :
    run δ (classFieldDefinitionEvaluation home name.evaluate body path flags) =
      field δ home name body path flags := by
  cases body <;> simp only [classFieldDefinitionEvaluation,field,Bind.bind,pure,run_bind,run_done]

def element (δ : Dispatch) (home : ObjectId) (flags : SourceFlags) :
    ClassMember → Effect ClassElementResult
  | .empty => success .empty
  | .field name body path =>
    followed (field δ home name body path flags) fun f => success (.field f)
  | .block body path =>
    followed (run δ (classElementClosure home body path flags)) fun fn => success (.block ⟨fn⟩)
  | .method tree name kind =>
    followed (run δ (methodDefinitionEvaluation tree name kind home false)) fun answer =>
      success (.ofMethod answer)
  | .generatorMethod tree name =>
    followed (run δ (generatorMethodDefinitionEvaluation tree name home false)) fun answer =>
      success (.ofMethod answer)

theorem run_element (item : ClassMember) :
    run δ (classElementEvaluation item home flags) = element δ home flags item := by
  cases item <;>
    simp only [classElementEvaluation,element,classStaticBlockDefinitionEvaluation,Bind.bind,
      pure,run_bind,run_done,run_field,followed_assoc,followed_success]

def step (δ : Dispatch) (flags : SourceFlags) (proto ctor : ObjectId)
    (node : ClassElementSyntax) :=
  element δ (if Grammar.isStatic node.node then ctor else proto) flags node.member

def collect (δ : Dispatch) (flags : SourceFlags) (proto ctor : ObjectId) :
    List ClassElementSyntax → Elements → Effect Elements
  | [], acc => success acc
  | x :: xs, acc =>
    followed (step δ flags proto ctor x) fun item =>
      match acc.add (Grammar.isStatic x.node) item with
      | none => unavailable
      | some more => collect δ flags proto ctor xs more

def pass (flags : SourceFlags) (proto ctor : ObjectId) (xs : List ClassElementSyntax)
    (initial : Elements) : Program Elements := do
  let mut acc := initial
  for x in xs do
    let static := Grammar.isStatic x.node
    let answer ← classElementEvaluation x.member (if static then ctor else proto) flags
    let some more := acc.add static answer | return ← required none
    acc := more
  return acc

theorem run_pass (xs : List ClassElementSyntax) (acc : Elements) :
    run δ (pass flags proto ctor xs acc) = collect δ flags proto ctor xs acc := by
  induction xs generalizing acc with
  | nil => exact run_done _
  | cons x xs ih =>
    unfold pass at *
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc,run_bind,run_element,collect,step]
    congr 1
    funext answer
    cases test : acc.add (Grammar.isStatic x.node) answer with
    | some more =>
      simp only [pure,run_done,followed_success]
      simp only [pure,Bind.bind,run_bind] at ih
      exact ih more
    | none =>
      funext h final out
      simp only [run_bind,run_missing,followed,unavailable]
      simp

theorem run_elements (tree : ClassSyntax) :
    run δ (evaluateElements tree proto ctor) =
      collect δ tree.sourceFlags proto ctor (nonConstructors tree) {} :=
  run_pass _ _

abbrev Observation := Bool × ClassElementResult

def instanceField : Observation → Option ClassFieldDefinition
  | (false,.field f) => some f
  | _ => none

def staticItem : Observation → Option StaticElement
  | (true,.field f) => some (.field f)
  | (_,.block b) => some (.block b)
  | _ => none

theorem add_order {acc next : Elements} (added : acc.add stat item = some next) :
    next.instanceFields = acc.instanceFields ++ (instanceField (stat,item)).toList ∧
    next.staticElements = acc.staticElements ++ (staticItem (stat,item)).toList := by
  cases item <;> cases stat <;> simp only [Elements.add,Bool.false_eq_true,ite_false,ite_true,
    Bind.bind,Option.bind,pure] at added
  all_goals try split at added
  all_goals cases added <;> simp [instanceField,staticItem]

/-- An observation is recorded only after successful ClassElementEvaluation.
An abrupt step terminates the scan at the first failing element and
cannot be confused with an empty result or with a failed assertion. -/
inductive Scan (δ : Dispatch) (flags : SourceFlags) (p c : ObjectId) :
    List ClassElementSyntax → Elements → Heap → Heap → Outcome Elements →
      List Observation → Prop
  | done : Scan δ flags p c [] acc h h (.ok acc) []
  | failed (bad : step δ flags p c x h last (.error err)) :
      Scan δ flags p c (x :: rest) acc h last (.error err) []
  | next (evaluated : step δ flags p c x h mid (.ok item))
      (added : acc.add (Grammar.isStatic x.node) item = some more)
      (later : Scan δ flags p c rest more mid last out log) :
      Scan δ flags p c (x :: rest) acc h last out ((Grammar.isStatic x.node,item) :: log)

theorem scan_iff {xs : List ClassElementSyntax} {acc : Elements} :
    collect δ flags proto ctor xs acc h final out ↔
      ∃ log, Scan δ flags proto ctor xs acc h final out log := by
  constructor
  · induction xs generalizing acc h with
    | nil => rintro ⟨rfl,rfl⟩; exact ⟨_,.done⟩
    | cons x xs ih =>
      rintro (⟨_,item,ran,tail⟩|⟨_,bad,rfl⟩)
      · cases result : acc.add (Grammar.isStatic x.node) item with
        | none => rw [result] at tail; exact False.elim tail
        | some more =>
          rw [result] at tail
          obtain ⟨_,later⟩ := ih tail
          exact ⟨_,.next ran result later⟩
      · exact ⟨_,.failed bad⟩
  · rintro ⟨log,proof⟩
    induction proof with
    | done => exact ⟨rfl,rfl⟩
    | failed bad => exact .inr ⟨_,bad,rfl⟩
    | next ran added _ ih => exact .inl ⟨_,_,ran,by simpa only [added] using ih⟩

theorem Scan.order {xs : List ClassElementSyntax} {acc : Elements}
    (scan : Scan δ flags proto ctor xs acc h final out log)
    (ok : out = .ok result) :
    log.map Prod.fst = xs.map (fun x => Grammar.isStatic x.node) ∧
    result.instanceFields = acc.instanceFields ++ log.filterMap instanceField ∧
    result.staticElements = acc.staticElements ++ log.filterMap staticItem := by
  induction scan with
  | done => cases ok; simp
  | failed => contradiction
  | next _ added _ ih =>
    obtain ⟨order,fields,statics⟩ := ih ok
    obtain ⟨a,b⟩ := add_order added
    simp only [List.map_cons,order,fields,statics,a,b,List.append_assoc,List.filterMap_cons]
    split <;> split <;> simp [*]

end Ecma262.Runtime.ClassAudit

module

public import Ecma262.Runtime.ArrowAudit.Name
public import Ecma262.Runtime.FunctionDefinitionAudit.Create

@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open FunctionDefinitionAudit ScriptSyntax

variable {initial : Realm} {opts : Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap} {ctx : ExecutionContext}
  {env : EnvId} {fn : ObjectId} {t : OrdinaryFunctionSyntax}

def prototype (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax) : ObjectId :=
  if t.asynchronous then ctx.realm.asyncFunctionProto else ctx.realm.functionProto

def closure (h : Heap) (ctx : ExecutionContext) (env : EnvId) (t : OrdinaryFunctionSyntax) : FunctionSlots :=
  slots h ctx t true env ctx.privateEnv

def cell (h : Heap) (ctx : ExecutionContext) (env : EnvId) (t : OrdinaryFunctionSyntax)
    (s : JSString) : Cell :=
  named (functionCell h ctx t (prototype ctx t) true env ctx.privateEnv) s

def installed (h : Heap) (ctx : ExecutionContext) (env : EnvId) (t : OrdinaryFunctionSyntax)
    (fn : ObjectId) (s : JSString) : Heap :=
  (created h ctx t (prototype ctx t) true env ctx.privateEnv fn).set fn (cell h ctx env t s)

/-- The allocation, length and name changes are all retained in order.
Name conversion for a Symbol uses its description from the original heap. -/
def Instantiated (h : Heap) (t : OrdinaryFunctionSyntax) (name : Option (Key ⊕ PrivateName))
    (final : Heap) (fn : ObjectId) : Prop :=
  ∃ ctx env s, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧ h.objects fn = none ∧
    s.val = nameUnits h (name.getD (.inl (.str JSString.empty))) ∧
    final = installed h ctx env t fn s

theorem instantiate (t : OrdinaryFunctionSyntax) (name : Option (Key ⊕ PrivateName)) :
    Runs (ecmaDispatch initial opts host policy) h (instantiateArrowFunctionExpression t name)
      final out ↔ ∃ fn, Instantiated h t name final fn ∧ out = .ok (.object fn) := by
  unfold instantiateArrowFunctionExpression
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨ctx,top,run⟩
    obtain ⟨env,present,next⟩ := EnvironmentRecords.required_iff.mp run
    obtain ⟨_,_,make,tail⟩ := Conventions.steps_iff.mp next
    obtain ⟨fn,fresh,same,rfl⟩ := (create_iff top t (prototype ctx t) true env ctx.privateEnv).mp make
    subst_vars
    obtain ⟨_,_,set,done⟩ := Conventions.steps_iff.mp tail
    obtain ⟨s,eq,same,rfl⟩ := (set_name_iff
      (created_get h ctx t (prototype ctx t) true env ctx.privateEnv fn) rfl rfl rfl _).mp set
    cases done
    exact ⟨fn,⟨ctx,env,s,top,present,fresh,eq,same⟩,rfl⟩
  · rintro ⟨fn,⟨ctx,env,s,top,present,fresh,eq,rfl⟩,rfl⟩
    refine ⟨ctx,top,EnvironmentRecords.required_iff.mpr ⟨env,present,?_⟩⟩
    refine Conventions.steps_iff.mpr ⟨_,.ok fn,(create_iff top t (prototype ctx t)
      true env ctx.privateEnv).mpr ⟨fn,fresh,rfl,rfl⟩,?_⟩
    refine Conventions.steps_iff.mpr ⟨_,.ok (),(set_name_iff (created_get ..) rfl rfl rfl
      _).mpr ⟨s,eq,rfl,rfl⟩,.done⟩

theorem anonymous (t : OrdinaryFunctionSyntax) (r : Realm) :
    (arrowExpression t).functionDefinition = true ∧
    (arrowExpression t).isAnonymousFunctionDefinition = true ∧
    (arrowExpression t).hasName = false ∧
    (arrowExpression t).named r = some (fun n => instantiateArrowFunctionExpression t (some n)) ∧
    (arrowExpression t).rhs r = .anonymous ((arrowExpression t).eval r)
      (fun s => instantiateArrowFunctionExpression t (some (.inl (.str s)))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem evaluation {r : Realm} (t : OrdinaryFunctionSyntax) :
    Runs (ecmaDispatch initial opts host policy) h ((arrowExpression t).eval r) final out ↔
      ∃ fn, Instantiated h t none final fn ∧ out = .ok (.value (.object fn)) := by
  constructor
  · intro run
    obtain ⟨_,_,make,next⟩ := Conventions.steps_iff.mp run
    obtain ⟨fn,made,rfl⟩ := (instantiate t none).mp make
    cases next
    exact ⟨fn,made,rfl⟩
  · rintro ⟨fn,made,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(instantiate t none).mpr ⟨fn,made,rfl⟩,.done⟩

theorem inference (t : OrdinaryFunctionSyntax) (r : Realm) (identifier : JSString) :
    Runs (ecmaDispatch initial opts host policy) h
      (AssignmentRhs.evaluate r (some identifier) ((arrowExpression t).rhs r)) final out ↔
      ∃ fn, Instantiated h t (some (.inl (.str identifier))) final fn ∧ out = .ok (.object fn) :=
  instantiate t _

theorem Instantiated.properties (made : Instantiated h t name final fn) :
    ∃ ctx env s, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      s.val = nameUnits h (name.getD (.inl (.str JSString.empty))) ∧
      final.objects fn = some (cell h ctx env t s) ∧
      (cell h ctx env t s).flavor = .function (closure h ctx env t) ∧
      (cell h ctx env t s).base.prototype = some (prototype ctx t) ∧
      (cell h ctx env t s).base.order = [lengthKey,key "name"] ∧
      (cell h ctx env t s).base.own lengthKey =
        some ⟨.data (.number (Number.ofInt (expectedArgumentCount t.params))) false,false,true⟩ ∧
      (cell h ctx env t s).base.own (key "name") = some ⟨.data (.string s) false,false,true⟩ ∧
      (cell h ctx env t s).base.own (key "prototype") = none ∧
      (cell h ctx env t s).homeObject = none ∧
      (cell h ctx env t s).callable = true ∧ (cell h ctx env t s).constructor = false := by
  obtain ⟨ctx,env,s,top,lexical,_,eq,rfl⟩ := made
  exact ⟨ctx,env,s,top,lexical,eq,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Instantiated.not_constructible (made : Instantiated h t name final fn)
    (δ : Dispatch) (args : List Value) (nt : ObjectId)
    (initial : Realm) (opts : Options) (host : Host) (policy : Option Sort.Policy) :
    Runs δ final (isCallable (.object fn)) final (.ok true) ∧
    Runs δ final (isConstructor (.object fn)) final (.ok false) ∧
    ∀ after out, ¬ Runs (ecmaDispatch initial opts host policy) final
      (invoke fn (.construct args nt)) after out := by
  obtain ⟨ctx,env,s,_,_,_,live,_⟩ := made.properties
  refine ⟨.step (.read live) .done,.step (.read live) .done,?_⟩
  intro after out run
  obtain ⟨_,_,found,bad,_⟩ := Conventions.method_iff.mp run
  rw [live] at found
  cases found
  contradiction

/-- The call neither binds its receiver nor requests an arguments
object. Its function record delegates this and super lookup outward. -/
theorem lexical (h : Heap) (ctx : ExecutionContext) (env : EnvId) (t : OrdinaryFunctionSyntax)
    (r : Realm) (fn : ObjectId) (code : FunctionCode) (args : List Value)
    (recv other : Value) (home : ObjectId → Option ObjectId) :
    let slots := closure h ctx env t
    let record := FunctionEnv.create fn true env none
    record.hasThis = false ∧ record.hasSuper home = false ∧
    ordinaryCallBindThis ctx slots.thisMode recv = .done () ∧
    ordinaryCall r fn slots code recv args = ordinaryCall r fn slots code other args ∧
    ∀ params expr fns names, argumentsObjectNeeded slots.thisMode params expr fns names = false :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

end Ecma262.Runtime.ArrowAudit

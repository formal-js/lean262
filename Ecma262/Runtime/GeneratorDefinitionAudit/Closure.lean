module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Prototype

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar FunctionDefinitionAudit ArrowAudit EnvironmentRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {ctx : ExecutionContext} {out : Outcome ObjectId}

abbrev FunctionName := Key ⊕ PrivateName

def make (r : Realm) (t : OrdinaryFunctionSyntax) (scope : EnvId)
    (priv : Option PrivateEnv) (name : FunctionName) : Program ObjectId := do
  let fn ← createGeneratorClosure r t scope priv
  nameGeneratorClosure r fn name t.asynchronous
  return fn

def closure (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax) (scope : EnvId)
    (priv : Option PrivateEnv) : Cell :=
  functionCell h ctx t (ctx.realm.generatorFunctionProto t.asynchronous) false scope priv

def createdWithName (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (priv : Option PrivateEnv) (fn : ObjectId) (name : JSString) : Heap :=
  (created h ctx t (ctx.realm.generatorFunctionProto t.asynchronous) false scope priv fn).set
    fn (named (closure h ctx t scope priv) name)

def completedHeap (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (priv : Option PrivateEnv) (fn proto : ObjectId) (name : JSString) : Heap :=
  attach (createdWithName h ctx t scope priv fn name) fn (named (closure h ctx t scope priv) name)
    ctx.realm t.asynchronous proto

/-- Both fresh identities and all writes, including writes to length and
name, are included. A Symbol name can require an unavailable String. -/
def Created (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (priv : Option PrivateEnv) (name : FunctionName)
    (final : Heap) (fn : ObjectId) : Prop :=
  ∃ proto s, h.objects fn = none ∧ h.objects proto = none ∧ proto ≠ fn ∧
    s.val = nameUnits h name ∧ final = completedHeap h ctx t scope priv fn proto s

private theorem unused (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax) (scope : EnvId)
    (priv : Option PrivateEnv) (fn proto : ObjectId) (s : JSString) :
    (createdWithName h ctx t scope priv fn s).objects proto = none ↔
      h.objects proto = none ∧ proto ≠ fn := by
  by_cases same : proto = fn
  · subst proto; rw [createdWithName,Heap.get_set]; simp
  · simp only [createdWithName,created,Heap.get_other _ _ _ _ same,ne_eq,same,not_false_eq_true,and_true]

theorem make_iff (top : h.contexts.head? = some ctx) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (priv : Option PrivateEnv) (name : FunctionName) :
    Runs (ecmaDispatch initial opts host policy) h (make ctx.realm t scope priv name) final out ↔
      ∃ fn, Created h ctx t scope priv name final fn ∧ out = .ok fn := by
  let proto := ctx.realm.generatorFunctionProto t.asynchronous
  have namedStep (fn : ObjectId) {last answer} :
      Runs (ecmaDispatch initial opts host policy) (created h ctx t proto false scope priv fn)
          (setFunctionName fn name) last answer ↔
        ∃ s : JSString, s.val = nameUnits h name ∧
          last = createdWithName h ctx t scope priv fn s ∧ answer = .ok () := by
    rw [set_name_iff (created_get ..) (slots := slots h ctx t false scope priv) rfl rfl rfl]
    have value : nameUnits (created h ctx t proto false scope priv fn) name = nameUnits h name := by
      rcases name with (_|_)|_ <;> rfl
    rw [value]
    rfl
  have installStep (fn : ObjectId) (s : JSString) {last answer} :
      Runs (ecmaDispatch initial opts host policy) (createdWithName h ctx t scope priv fn s)
          (setGeneratorPrototype ctx.realm fn t.asynchronous) last answer ↔
        ∃ p, (h.objects p = none ∧ p ≠ fn) ∧
          last = completedHeap h ctx t scope priv fn p s ∧ answer = .ok () := by
    have live : (createdWithName h ctx t scope priv fn s).objects fn =
        some (named (closure h ctx t scope priv) s) := Heap.get_set ..
    rw [prototype_iff live (slots := slots h ctx t false scope priv) rfl rfl rfl]
    simp only [unused]
    rfl
  unfold make nameGeneratorClosure createGeneratorClosure
  simp only [Bind.bind,Program.bind_assoc]
  constructor
  · intro run
    obtain ⟨_,_,alloc,next⟩ := Conventions.steps_iff.mp run
    obtain ⟨fn,free,rfl,rfl⟩ := (create_iff top t proto false scope priv).mp alloc
    obtain ⟨_,_,setName,next⟩ := Conventions.steps_iff.mp next
    obtain ⟨s,units,rfl,rfl⟩ := (namedStep fn).mp setName
    obtain ⟨_,_,install,ret⟩ := Conventions.steps_iff.mp next
    obtain ⟨p,⟨vacant,ne⟩,rfl,rfl⟩ := (installStep fn s).mp install
    cases ret
    exact ⟨fn,⟨p,s,free,vacant,ne,units,rfl⟩,rfl⟩
  · rintro ⟨fn,⟨p,s,free,vacant,ne,units,rfl⟩,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,
      (create_iff top t proto false scope priv).mpr ⟨fn,free,rfl,rfl⟩,
      Conventions.steps_iff.mpr ⟨_,_,(namedStep fn).mpr ⟨s,units,rfl,rfl⟩,
        Conventions.steps_iff.mpr ⟨_,_,(installStep fn s).mpr ⟨p,⟨vacant,ne⟩,rfl,rfl⟩,.done⟩⟩⟩

theorem declaration_iff (top : h.contexts.head? = some ctx) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (priv : Option PrivateEnv) (binding : Option JSString) :
    Runs (ecmaDispatch initial opts host policy) h
      (instantiateGeneratorDeclaration t binding scope priv) final out ↔
      ∃ fn, Created h ctx t scope priv (.inl (.str (binding.getD (lit "default")))) final fn ∧
        out = .ok fn := by
  unfold instantiateGeneratorDeclaration
  erw [context_iff]
  rw [top]
  simpa only [Option.some.injEq,exists_eq_left'] using!
    (make_iff (initial := initial) (opts := opts) (host := host) (policy := policy)
      (final := final) (out := out) top t scope priv (.inl (.str (binding.getD (lit "default")))))

/-- The function and its prototype have different direct prototypes.
The function has [[Call]] but no [[Construct]]. Its instance-specific
prototype is extensible and has no own properties, in particular no
own constructor. -/
theorem Created.shape (proof : Created h ctx t scope priv name final fn) :
    ∃ proto s cell, h.objects fn = none ∧ h.objects proto = none ∧ proto ≠ fn ∧
      s.val = nameUnits h name ∧ final.objects proto = some (prototype ctx.realm t.asynchronous) ∧
      final.objects fn = some cell ∧ cell.callable = true ∧ cell.constructor = false ∧
      cell.realm = some ctx.realm ∧ cell.flavor = .function (slots h ctx t false scope priv) ∧
      cell.base.prototype = some (ctx.realm.generatorFunctionProto t.asynchronous) ∧
      cell.base.own lengthKey = some ⟨.data (.number (Number.ofInt (expectedArgumentCount t.params)))
        false,false,true⟩ ∧
      cell.base.own (key "name") = some ⟨.data (.string s) false,false,true⟩ ∧
      cell.base.own (key "prototype") = some (property proto) ∧
      final.contexts = h.contexts ∧ final.envs = h.envs := by
  obtain ⟨p,s,free,vacant,ne,units,rfl⟩ := proof
  refine ⟨p,s,_,free,vacant,ne,units,?_,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · rw [completedHeap,attach,Heap.get_other _ _ _ _ ne,Heap.get_set]
  · simp only [install,Ordinary.put,ite_true]

end Ecma262.Runtime.GeneratorDefinitionAudit

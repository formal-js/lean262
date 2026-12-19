module

public import Ecma262.Runtime.GeneratorFunctionsInheritance
public import Ecma262.Runtime.GeneratorFunctionsMethods
public import Ecma262.Runtime.GeneratorFunctionsSource

@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions

set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {caller r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {s : FunctionSlots} {h f : Heap} {fn g parent : ObjectId}
    {mode : Bool} {ctx : ExecutionContext} {program : FunctionCode} {v : Value}

/-- In particular, a default parameter may assign to the function's own
prototype. This is the value in the heap *after* parameter initialization.
The returned object uses this new prototype, even if it differs from the
one installed at function creation. No body statements need to run. -/
theorem Ready.invoke {mid bound prepared : Heap} {recv : Value} {args : List Value}
    {c : Cell} {w e b : Bool} {here : ExecutionContext} {rest : ContextStack}
    (ready : Ready h fn r s) (compiled : compileFunction r s opts = .ok program)
    (setup : Runs (ecmaDispatch caller opts host policy) h
      (prepareForOrdinaryCall r fn s none) mid (.ok ctx))
    (bind : Runs (ecmaDispatch caller opts host policy) {mid with contexts := ctx :: mid.contexts}
      (ordinaryCallBindThis ctx s.thisMode recv) bound (.ok ()))
    (inst : Runs (ecmaDispatch caller opts host policy) bound
      (functionDeclarationInstantiation r fn s program args) prepared (.ok ()))
    (live : prepared.objects fn = some c) (kind : c.flavor = .function s)
    (own : c.base.own (key "prototype") = some ⟨.data (.object parent) w,e,b⟩)
    (top : prepared.contexts = here :: rest) (free : prepared.objects g = none)
    (fresh : prepared.generators g = none) :
    ∃ final, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
        final (.ok (.object g)) ∧
      Suspended final g s.asynchronous parent (task r s program) ∧ final.contexts = mid.contexts := by
  let δ := ecmaDispatch caller opts host policy
  let last := parked (staged prepared s.asynchronous g parent) g here rest (task r s program)
  have init : Started prepared s.asynchronous parent g (task r s program) last :=
    ⟨here,rest,top,free,fresh,rfl⟩
  have lookup : Runs δ prepared
      (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto s.asynchronous))
      prepared (.ok parent) := by
    unfold getPrototypeFromConstructor
    exact Runs.bind_normal ((data live kind own _ _).mpr ⟨rfl,rfl⟩) .done
  exact ⟨{last with contexts := mid.contexts},(ready.normal compiled _ _).mpr
    ⟨_,_,_,_,_,_,_,_,setup,bind,inst,lookup,init,rfl,rfl⟩,
    ⟨init.suspended.instanceCell,init.suspended.saved⟩,rfl⟩

/-- Starting at the public constructor, covering an arbitrary newTarget,
then invoking the newly created function. Recompilation is a separate
obligation so this does not assume compiler totality. -/
theorem Constructor.invocation {o target : ObjectId}
    (code : Constructor mode r h fn) (args : List Value)
    (made : Runs (ecmaDispatch caller opts host policy) h
      (construct fn args (some target)) f (.ok o)) :
    let δ := ecmaDispatch caller opts host policy
    ∃ owner s parent proto,
      Instance f o owner s parent (lit "anonymous") proto r ∧
      s.asynchronous = mode ∧ s.scope = r.globalEnv ∧ s.privateEnv = none ∧
      ∀ program, compileFunction owner s opts = .ok program →
      ∀ recv actuals final value,
        (Runs δ f (call (.object o) recv actuals) final (.ok value) ↔
          Call δ f o owner s program recv actuals final value) ∧
        (Runs δ f (call (.object o) recv actuals) final (.ok value) →
          ∃ g base, value = .object g ∧ Suspended final g mode base (task owner s program)) := by
  intro δ
  obtain ⟨owner,s,parent,proto,shape,tag,scope,priv,_⟩ := code.created args made
  refine ⟨owner,s,parent,proto,shape,tag,scope,priv,?_⟩
  intro program compiled recv actuals final value
  refine ⟨shape.ready.normal compiled recv actuals,fun ran => ?_⟩
  rw [← tag]
  exact ((shape.ready.normal compiled recv actuals).mp ran).suspended

end Ecma262.Runtime.GeneratorFunctions

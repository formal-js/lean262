module

public import Ecma262.Runtime.GeneratorFunctionsStart
public import Ecma262.Runtime.AsyncFunctionAuditExecution

@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open Grammar StringInstances
open SourceSuccess (bind_ok)
open AsyncFunctionAudit (entered_iff callable)
open GeneratorDefinitionAudit (property)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {caller r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {s : FunctionSlots} {h f : Heap} {fn g parent proto : ObjectId}
    {mode : Bool} {ctx : ExecutionContext} {stmt : Statement} {init : Program Unit}
    {program : FunctionCode} {text : JSString} {v : Value}

/-- The callee need not have a Construct method. Its ordinary data property
is read in the heap available after arguments and parameter initializers. -/
theorem data {c : Cell} {w e b : Bool} (live : h.objects fn = some c)
    (kind : c.flavor = .function s)
    (own : c.base.own (key "prototype") = some ⟨.data v w,e,b⟩) :
    Query (ecmaDispatch caller opts host policy) h (get fn (key "prototype")) v := by
  let δ := ecmaDispatch caller opts host policy
  have dispatch {α} (m : Method α) : δ.body h.contexts fn c m =
      functionBody ((h.contexts.head?.map ExecutionContext.realm).getD caller) opts fn c s m := by
    simp only [δ,ecmaDispatch,kind]
  have read : Query δ h (invoke fn (.own (key "prototype"))) (some ⟨.data v w,e,b⟩) := by
    have d := dispatch (.own (key "prototype"))
    simp only [functionBody,ordinaryBody,own] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  intro after out
  unfold get
  rw [invoke_iff (p := ordinaryGet fn _ _) live (dispatch (.get _ _))]
  exact read.bind_iff.trans (Query.done _ _ _ _ _)

theorem Instance.select (info : Instance h fn owner s parent text proto r) :
    Query (ecmaDispatch caller opts host policy) h
      (getPrototypeFromConstructor owner fn (fun realm => realm.generatorProto s.asynchronous)) proto := by
  obtain ⟨_,live,kind,_,_,_,_,own,_⟩ := info.live
  unfold getPrototypeFromConstructor
  apply (data (v := .object proto) (w := true) (e := false) (b := false) live kind own).bind
  exact Query.done _ _ _

theorem primitive {c : Cell} {w e b : Bool}
    (live : h.objects fn = some c) (kind : c.flavor = .function s) (origin : c.realm = some owner)
    (own : c.base.own (key "prototype") = some ⟨.data v w,e,b⟩)
    (scalar : ∀ p, v ≠ .object p) (r : Realm) :
    Runs (ecmaDispatch caller opts host policy) h
      (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto s.asynchronous)) h
      (.ok (owner.generatorProto s.asynchronous)) := by
  unfold getPrototypeFromConstructor
  apply Runs.bind_normal ((data live kind own _ _).mpr ⟨rfl,rfl⟩)
  cases v <;> first | exact Runs.bind_normal (CollectionInstances.realm_of r owner live origin) .done
                     | exact (scalar _ rfl).elim

def task (r : Realm) (s : FunctionSlots) (program : FunctionCode) :=
  evaluateFunctionStatementList r program.body (if s.asynchronous then some (await r) else none)

def inside (r : Realm) (fn : ObjectId) (s : FunctionSlots) (program : FunctionCode)
    (recv : Value) (args : List Value) (ctx : ExecutionContext) : Program Value := do
  ordinaryCallBindThis ctx s.thisMode recv
  evaluateGeneratorBody r fn s.asynchronous (functionDeclarationInstantiation r fn s program args)
    (task r s program)

theorem Ready.dispatch (ready : Ready h fn r s)
    (compiled : compileFunction r s opts = .ok program) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
    Runs (ecmaDispatch caller opts host policy) h
      (Program.bind (prepareForOrdinaryCall r fn s none) fun ctx =>
        withContext ctx (exposeThrow r (inside r fn s program recv args ctx))) f out := by
  obtain ⟨_,live,kind,owner,yes,_⟩ := ready.live
  rw [callable live yes,ArrowAudit.called live kind owner compiled]
  unfold ordinaryCall inside
  simp only [ready.ordinary,Bool.false_eq_true,ite_false]
  have eq : evaluateFunctionBody r fn s program args =
      evaluateGeneratorBody r fn s.asynchronous (functionDeclarationInstantiation r fn s program args)
        (task r s program) := by
    unfold evaluateFunctionBody task
    rw [ready.notField,ready.body]
    cases s.asynchronous <;> rfl
  rw [eq]
  rfl

def Call (δ : Dispatch) (h : Heap) (fn : ObjectId) (r : Realm) (s : FunctionSlots)
    (program : FunctionCode) (recv : Value) (args : List Value) (f : Heap) (v : Value) : Prop :=
  ∃ mid ctx bound prepared after parent g last,
    Runs δ h (prepareForOrdinaryCall r fn s none) mid (.ok ctx) ∧
    Runs δ {mid with contexts := ctx :: mid.contexts} (ordinaryCallBindThis ctx s.thisMode recv)
      bound (.ok ()) ∧
    Runs δ bound (functionDeclarationInstantiation r fn s program args) prepared (.ok ()) ∧
    Runs δ prepared (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto s.asynchronous))
      after (.ok parent) ∧
    Started after s.asynchronous parent g (task r s program) last ∧
    v = .object g ∧ f = {last with contexts := mid.contexts}

theorem Ready.normal (ready : Ready h fn r s)
    (compiled : compileFunction r s opts = .ok program) (recv : Value) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (call (.object fn) recv args) f (.ok v) ↔ Call δ h fn r s program recv args f v := by
  intro δ
  rw [ready.dispatch compiled]
  constructor
  · intro run
    obtain ⟨mid,ctx,prepare,wrap⟩ := bind_ok run
    obtain ⟨last,ran,reset⟩ := entered_iff.mp wrap
    obtain ⟨bound,_,bind,body⟩ := bind_ok ran
    rcases evaluate_iff.mp body with ⟨_,_,bad⟩|⟨prepared,init,rest⟩
    · contradiction
    rcases rest with ⟨_,_,bad⟩|⟨after,parent,g,lookup,started,eq⟩
    · contradiction
    exact ⟨mid,ctx,bound,prepared,after,parent,g,last,prepare,bind,init,lookup,started,
      Except.ok.inj eq,reset⟩
  · rintro ⟨mid,ctx,bound,prepared,after,parent,g,last,prepare,bind,init,lookup,started,rfl,rfl⟩
    exact Runs.bind_normal prepare (entered_iff.mpr ⟨last,Runs.bind_normal bind
      (evaluate_iff.mpr (.inr ⟨_,init,.inr ⟨_,_,_,lookup,started,rfl⟩⟩)),rfl⟩)

/-- Async generator invocations also throw parameter exceptions
synchronously, without allocating a generator or returning a promise. -/
theorem Ready.thrown {mid bound : Heap} {args : List Value} {recv reason : Value}
    (ready : Ready h fn r s) (compiled : compileFunction r s opts = .ok program)
    (setup : Runs (ecmaDispatch caller opts host policy) h
      (prepareForOrdinaryCall r fn s none) mid (.ok ctx))
    (bind : Runs (ecmaDispatch caller opts host policy) {mid with contexts := ctx :: mid.contexts}
      (ordinaryCallBindThis ctx s.thisMode recv) bound (.ok ()))
    (bad : Runs (ecmaDispatch caller opts host policy) bound
      (functionDeclarationInstantiation r fn s program args) f (.error (.thrown reason))) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      {f with contexts := mid.contexts} (.error (.thrown reason)) := by
  rw [ready.dispatch compiled]
  apply Runs.bind_normal setup
  apply withContext_restores
  apply Runs.expose_thrown
  exact Runs.bind_normal bind (evaluate_iff.mpr (.inl ⟨_,bad,rfl⟩))

structure Suspended (h : Heap) (g : ObjectId) (mode : Bool) (parent : ObjectId)
    (stmt : Statement) : Prop where
  instanceCell : h.objects g = some (initial mode parent)
  saved : ∃ ctx, h.generators g = some (frame ctx g stmt)

theorem Started.suspended (built : Started h mode parent g stmt f) :
    Suspended f g mode parent stmt := by
  obtain ⟨ctx,rest,_,_,_,rfl⟩ := built
  exact ⟨(staged_get ..).1,ctx,by simp [parked,Heap.storeFrame]⟩

theorem Call.suspended {δ : Dispatch} {recv : Value} {args : List Value}
    (run : Call δ h fn r s program recv args f v) :
    ∃ g parent, v = .object g ∧ Suspended f g s.asynchronous parent (task r s program) := by
  obtain ⟨_,_,_,_,_,parent,g,_,_,_,_,_,start,rfl,rfl⟩ := run
  exact ⟨g,parent,rfl,start.suspended.instanceCell,start.suspended.saved⟩

theorem Suspended.describe (proof : Suspended h g mode parent stmt) :
    ∃ cell saved, h.objects g = some cell ∧ cell.base.prototype = some parent ∧
      cell.base.extensible = true ∧ cell.base.order = [] ∧ cell.flavor = .ordinary ∧
      cell.generatorSlots = some ⟨mode,none,.suspendedStart,[]⟩ ∧
      h.generators g = some saved ∧ saved.context.generator = some g ∧
      (∀ input, saved.resume input = stmt) := by
  obtain ⟨ctx,found⟩ := proof.saved
  exact ⟨_,_,proof.instanceCell,rfl,rfl,rfl,rfl,rfl,found,rfl,fun _ => rfl⟩

end Ecma262.Runtime.GeneratorFunctions

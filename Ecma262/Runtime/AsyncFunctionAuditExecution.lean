module

public import Ecma262.Runtime.AsyncFunctionAuditInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open Grammar ReferenceRecords
open SourceSuccess (bind_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r caller : Realm} {h f : Heap} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx : ExecutionContext} {s : FunctionSlots} {parent : ObjectId} {text : JSString}
    {v : Value} {code : FunctionCode}

theorem callable {c : Cell} (live : h.objects fn = some c) (yes : c.callable = true)
    (recv : Value) (args : List Value) :
    Runs δ h (call (.object fn) recv args) f out ↔ Runs δ h (invoke fn (.call recv args)) f out := by
  change Runs _ _ (Program.bind (read fn) (fun c =>
    if c.callable then invoke fn (.call recv args) else .raise .typeError)) _ _ ↔ _
  constructor
  · intro ran
    cases ran with
    | step cmd tail =>
      obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases live.symm.trans found
      simpa only [Program.bind,yes,ite_true] using tail
  · intro ran
    refine .step (.read live) ?_
    simpa only [Program.bind,yes,ite_true] using ran

/-- Call-relevant slots. Name, length and the object's own prototype
property may have changed since the closure was created. -/
structure Ready (h : Heap) (fn : ObjectId) (r : Realm) (s : FunctionSlots) : Prop where
  async : s.asynchronous = true
  ordinary : s.classConstructor = false
  notField : s.fieldInitializerName = none
  body : s.code.symbol = some .AsyncFunctionBody ∨ s.code.symbol = some .AsyncConciseBody
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some r ∧ c.callable = true

theorem Instance.ready (made : Instance h fn r s parent text)
    (body : s.code.symbol = some .AsyncFunctionBody ∨ s.code.symbol = some .AsyncConciseBody) :
    Ready h fn r s := by
  obtain ⟨_,found,kind,realm,callable,_⟩ := made.live
  exact ⟨made.async,made.ordinary,made.notField,body,_,found,kind,realm,callable⟩

def task (r : Realm) (s : FunctionSlots) (code : FunctionCode) : Statement :=
  if s.code.symbol == some .AsyncConciseBody && s.code.children.length == 1 then code.body.run
  else evaluateFunctionStatementList r code.body (some (await r))

def inside (r : Realm) (fn : ObjectId) (s : FunctionSlots) (code : FunctionCode)
    (recv : Value) (args : List Value) (ctx : ExecutionContext) : Program Value := do
  ordinaryCallBindThis ctx s.thisMode recv
  let cap ← newIntrinsicCapability r
  startAsyncBody r cap (functionDeclarationInstantiation r fn s code args) (task r s code)

/-- Includes failures at preparation, this binding and capability creation.
The function realm comes from the closure, independently of the caller. -/
theorem Ready.dispatch (ready : Ready h fn r s)
    (compiled : compileFunction r s opts = .ok code) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
    Runs (ecmaDispatch caller opts host policy) h
      (Program.bind (prepareForOrdinaryCall r fn s none) fun ctx =>
        withContext ctx (exposeThrow r (inside r fn s code recv args ctx))) f out := by
  obtain ⟨_,live,kind,owner,yes⟩ := ready.live
  rw [callable live yes,ArrowAudit.called live kind owner compiled]
  unfold ordinaryCall inside
  simp only [ready.ordinary,Bool.false_eq_true,ite_false]
  have eq : evaluateFunctionBody r fn s code args = evaluateAsyncFunctionBody r fn s code args := by
    unfold evaluateFunctionBody
    rcases ready.body with goal | goal <;> rw [ready.notField,goal,ready.async] <;> rfl
  rw [eq]
  rfl

private def replaced : {α : Type} → Command α → Effect α
  | _, .replaceContexts stack => fun h f out => f = {h with contexts := stack} ∧ out = .ok ()
  | _, _ => fun _ _ _ => True

private theorem stack {cmd : Command α} (step : Executes δ h cmd f out) :
    replaced cmd h f out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem entered_iff {p : Program α} {a : α} :
    Runs δ h (withContext ctx (exposeThrow r p)) f (.ok a) ↔
      ∃ last, Runs δ {h with contexts := ctx :: h.contexts} p last (.ok a) ∧
        f = {last with contexts := h.contexts} := by
  constructor
  · intro ran
    cases ran with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases tail with
      | step cmd tail =>
        obtain ⟨rfl,rfl⟩ := stack cmd
        change Runs δ _ (Program.bind (exposeThrow r p).capture (fun result =>
          Program.bind (Program.issue (.replaceContexts _))
            (fun _ => .endWith result))) f (.ok a) at tail
        obtain ⟨last,_,captured,rest⟩ := Conventions.steps_iff.mp tail
        obtain ⟨_,rfl,body⟩ := JobCallback.uncapture captured
        cases rest with
        | step cmd done =>
          obtain ⟨rfl,rfl⟩ := stack cmd
          cases done
          unfold exposeThrow at body
          obtain ⟨_,_,seen,rest⟩ := Conventions.steps_iff.mp body
          obtain ⟨answer,rfl,actual⟩ := JobCallback.uncapture seen
          cases answer
          · obtain ⟨_,_,_,bad⟩ := bind_ok rest
            cases bad
          · cases rest
            exact ⟨_,actual,rfl⟩
  · rintro ⟨_,run,rfl⟩
    exact withContext_restores _ _ _ _ _ _ (run.expose_normal r)

/-- The two branches of EvaluateAsyncFunctionBody, including async arrows.
Instantiation failures skip body evaluation, even if a parameter initialized
part of the function environment before throwing. -/
def Start (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (init : Program Unit)
    (stmt : Statement) (h f : Heap) : Prop :=
  (∃ mid ctx, Runs δ h init mid (.ok ()) ∧ mid.contexts.head? = some ctx ∧
    AsyncRun δ mid ctx cap (completed r stmt) f) ∨
  (∃ mid err before reason ignored, Runs δ h init mid (.error err) ∧
    Runs δ mid (thrownValue r err) before (.ok reason) ∧
    Runs δ before (call (.object cap.reject) .undefined [reason]) f (.ok ignored))

theorem start_iff (r : Realm) (cap : PromiseCapability) (init : Program Unit) (stmt : Statement) :
    Runs δ h (startAsyncBody r cap init stmt) f (.ok v) ↔
      Start δ r cap init stmt h f ∧ v = .object cap.promise := by
  change run _ _ _ _ _ ↔ _
  rw [ArrowAudit.start_body]
  constructor
  · rintro ⟨mid,answer,ran,rest⟩
    cases answer with
    | ok =>
      obtain ⟨ctx,top,exec,eq⟩ := rest
      exact ⟨.inl ⟨mid,ctx,ran,top,exec⟩,Except.ok.inj eq⟩
    | error e =>
      rcases rest with ⟨before,reason,thrown,tail⟩ | ⟨_,_,bad⟩
      · rcases tail with ⟨_,ignored,send,rfl,eq⟩ | ⟨_,_,bad⟩
        · exact ⟨.inr ⟨mid,e,before,reason,ignored,ran,thrown,send⟩,Except.ok.inj eq⟩
        · contradiction
      · contradiction
  · rintro ⟨(⟨mid,ctx,ran,top,exec⟩|⟨mid,e,before,reason,ignored,ran,thrown,send⟩),rfl⟩
    · exact ⟨mid,.ok (),ran,ctx,top,exec,rfl⟩
    · exact ⟨mid,.error e,ran,.inl ⟨before,reason,thrown,.inl ⟨_,ignored,send,rfl,rfl⟩⟩⟩

theorem Ready.normal (ready : Ready h fn r s)
    (compiled : compileFunction r s opts = .ok code) (recv : Value) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (call (.object fn) recv args) f (.ok v) ↔
    ∃ mid ctx bound allocated cap last,
      Runs δ h (prepareForOrdinaryCall r fn s none) mid (.ok ctx) ∧
      Runs δ {mid with contexts := ctx :: mid.contexts} (ordinaryCallBindThis ctx s.thisMode recv)
        bound (.ok ()) ∧
      Runs δ bound (newPromiseCapability r (.object r.promiseConstructor)) allocated (.ok cap) ∧
      Start δ r cap (functionDeclarationInstantiation r fn s code args) (task r s code)
        allocated last ∧ v = .object cap.promise ∧ f = {last with contexts := mid.contexts} := by
  intro δ
  rw [ready.dispatch compiled]
  constructor
  · intro ran
    obtain ⟨mid,ctx,setup,wrap⟩ := bind_ok ran
    obtain ⟨last,body,reset⟩ := entered_iff.mp wrap
    unfold inside at body
    obtain ⟨bound,_,bind,rest⟩ := bind_ok body
    obtain ⟨allocated,cap,create,start⟩ := bind_ok rest
    obtain ⟨init,same⟩ := (start_iff ..).mp start
    exact ⟨mid,ctx,bound,allocated,cap,last,setup,bind,create,init,same,reset⟩
  · rintro ⟨mid,ctx,bound,allocated,cap,last,setup,bind,create,init,rfl,rfl⟩
    exact Runs.bind_normal setup (entered_iff.mpr ⟨last,Runs.bind_normal bind
      (Runs.bind_normal create ((start_iff ..).mpr ⟨init,rfl⟩)),rfl⟩)

end Ecma262.Runtime.AsyncFunctionAudit

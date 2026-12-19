module

public import Ecma262.Runtime.InvariantAudit.CallableBodies
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

open ReferenceRecords

variable {p : Program α}

theorem Framed.bind {k : α → Program β} (first : Framed P δ h p)
    (more : ∀ g x, Runs δ h p g (.ok x) → Framed P δ g (k x)) :
    Framed P δ h (p.bind k) := by
  intro f out run
  rcases Conventions.question_iff.mp run with ⟨g,x,head,rest⟩ | ⟨e,head,rfl⟩
  · obtain ⟨effect,ok⟩ := more g x head _ _ rest
    exact ⟨.thenDo (first _ _ head).1 effect,ok⟩
  obtain ⟨effect,ok⟩ := first _ _ head
  cases e <;> first | contradiction | exact ⟨effect,rfl⟩

theorem Framed.expose (frame : Framed P δ h p) : Framed P δ h (exposeThrow r p) := by
  intro f out exec
  change run δ (Program.bind p.capture _) _ _ _ at exec
  rw [ArgumentAudit.run_inspect] at exec
  obtain ⟨g,result,body,rest⟩ := exec
  obtain ⟨effect,allowed⟩ := frame g result body
  cases result with
  | ok => cases rest;exact ⟨effect,rfl⟩
  | error e =>
    cases e with
    | thrown => cases rest;exact ⟨effect,rfl⟩
    | returned => contradiction
    | fault kind =>
      change run δ (Program.bind (thrownValue r (.fault kind)) _) _ _ _ at rest
      rw [run_bind] at rest
      simp only [thrownValue,Bind.bind,run_bind,run_alloc] at rest
      rcases rest with ⟨_,_,head,last⟩|⟨_,head,_⟩
      · rcases head with ⟨_,_,⟨_,free,rfl,_⟩,done⟩|⟨_,⟨_,_,_,bad⟩,_⟩
        · cases done;cases last;exact ⟨.thenDo effect (.grow (.alloc free _)),rfl⟩
        contradiction
      rcases head with ⟨_,_,_,done⟩|⟨_,⟨_,_,_,bad⟩,_⟩
      · cases done
      contradiction

theorem Framed.context {ctx : ExecutionContext}
    (frame : Framed P δ {h with contexts := ctx :: h.contexts} p) :
    Framed P δ h (withContext ctx p) := by
  intro f out exec
  obtain ⟨_,body,rfl⟩ := GlobalAudit.restored.mp exec
  obtain ⟨effect,ok⟩ := frame _ _ body
  refine ⟨.thenDo (.thenDo ?_ effect) ?_,ok⟩ <;> exact .grow (fun _ _ live => live)

def context (home : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId) :
    ExecutionContext :=
  {realm := home,function := some fn,origin := s.origin,lexical := some id,
   templateRoot := s.site.root,variableEnv := some id,privateEnv := s.privateEnv}

def push (home : Realm) (fn : ObjectId) (s : FunctionSlots) (target : Option ObjectId)
    (h : Heap) (id : EnvId) : Heap :=
  let env := Environment.function (.create fn (s.thisMode == .lexical) s.scope target)
  {EnvironmentRecords.store h id env with contexts := context home fn s id :: h.contexts}

/-- This is precisely the heap at which EvaluateBody is entered in
a derived constructor. The environment identifier is chosen freshly;
no allocation of a receiver precedes the call. -/
def entered (home : Realm) (fn : ObjectId) (s : FunctionSlots)
    (target : ObjectId) (h : Heap) (id : EnvId) : Heap :=
  push home fn s (some target) h id

theorem derived (s : FunctionSlots) (code : FunctionCode) (args : List Value) (target : ObjectId)
    (body : ∀ id, h.envs id = none → Framed P δ (entered home o s target h id)
      (evaluateFunctionBody home o s code args)) :
    Framed P δ h (ordinaryConstruct r home o s .derived code args target) := by
  unfold ordinaryConstruct
  apply Framed.expose
  intro f out exec
  cases exec with
  | step newEnv rest =>
    obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence newEnv
    cases rest with
    | step resolved next =>
      obtain ⟨_,same,rfl,rfl⟩ := EnvironmentRecords.evidence resolved
      cases same
      have result := Framed.bind (k := constructorResult none id)
        (Framed.context (Framed.expose (r := home) (body id fresh)))
        (fun _ v _ => finish_constructor none id v)
      obtain ⟨effect,ok⟩ := result _ _ next
      refine ⟨.thenDo ?_ effect,ok⟩
      exact .grow (fun _ _ live => live)

/-- The condition on EvaluateBody is imposed only following a successful
this binding in an actual fresh function environment. Native faults are
promoted in the callee realm before context restoration. -/
theorem call (s : FunctionSlots) (code : FunctionCode) (recv : Value) (args : List Value)
    (body : s.classConstructor = false → ∀ id, h.envs id = none → ∀ g,
      Runs δ (push home o s none h id) (ordinaryCallBindThis (context home o s id) s.thisMode recv)
        g (.ok ()) → Framed P δ g (evaluateFunctionBody home o s code args)) :
    Framed P δ h (ordinaryCall home o s code recv args) := by
  cases cls : s.classConstructor with
  | true => exact class_call cls code recv args
  | false =>
    intro f out exec
    cases exec with
    | step newEnv rest =>
      obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence newEnv
      have joined := Framed.bind (k := fun _ => evaluateFunctionBody home o s code args)
        (bind_receiver (context home o s id) s.thisMode recv)
        (fun g _ ok => body cls id fresh g ok)
      have result := Framed.context (ctx := context home o s id)
        (Framed.expose (r := home) joined)
      simp only [Program.bind,cls,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨effect,ok⟩ := result _ _ rest
      refine ⟨.thenDo ?_ effect,ok⟩
      exact .grow (fun _ _ live => live)

/-- The observable part of the initial receiver allocation is the
prototype lookup on newTarget, including possible fallback realm lookup. -/
theorem allocate_receiver (target : ObjectId)
    (proto : Framed P δ h (getPrototypeFromConstructor r target Realm.objectProto)) :
    Framed P δ h (ordinaryCreateFromConstructor r target Realm.objectProto) := by
  unfold ordinaryCreateFromConstructor
  apply Framed.bind proto
  intro g prototype _ f ans exec
  change run δ (alloc _) g f ans at exec
  rw [run_alloc] at exec
  obtain ⟨_,free,rfl,rfl⟩ := exec
  exact ⟨.grow (.alloc free _),rfl⟩

/-- The hypothesis on initialization and code is restricted to the
actual successful this-binding and initialization runs. No requirement
on running the body is imposed if initialization failed. -/
theorem base (s : FunctionSlots) (code : FunctionCode) (args : List Value) (target : ObjectId)
    (proto : Framed P δ h (getPrototypeFromConstructor r target Realm.objectProto))
    (work : ∀ mid obj, Runs δ h (ordinaryCreateFromConstructor r target Realm.objectProto)
        mid (.ok obj) → ∀ id, mid.envs id = none → ∀ g,
      Runs δ (push home o s (some target) mid id)
        (ordinaryCallBindThis (context home o s id) s.thisMode (.object obj)) g (.ok ()) →
      Framed P δ g (initializeInstanceElements home obj o) ∧
        ∀ g', Runs δ g (initializeInstanceElements home obj o) g' (.ok ()) →
          Framed P δ g' (evaluateFunctionBody home o s code args)) :
    Framed P δ h (ordinaryConstruct r home o s .base code args target) := by
  unfold ordinaryConstruct
  apply Framed.expose
  simp only [Bind.bind,show (ConstructorKind.base == .base) = true from rfl,↓reduceIte]
  apply Framed.bind (allocate_receiver target proto)
  intro mid obj created f out exec
  cases exec with
  | step newEnv rest =>
    obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence newEnv
    cases rest with
    | step resolved next =>
      obtain ⟨_,same,rfl,rfl⟩ := EnvironmentRecords.evidence resolved
      cases same
      have init := work mid obj created id fresh
      have joined := Framed.bind
        (k := fun _ => Program.bind (initializeInstanceElements home obj o)
          (fun _ => evaluateFunctionBody home o s code args))
        (bind_receiver (context home o s id) s.thisMode (.object obj))
        (fun g _ ok => Framed.bind (init g ok).1 (fun g' _ good => (init g ok).2 g' good))
      have result := Framed.bind (k := constructorResult (some obj) id)
        (Framed.context (ctx := context home o s id) (Framed.expose (r := home) joined))
        (fun _ v _ => finish_constructor (some obj) id v)
      obtain ⟨effect,ok⟩ := result _ _ next
      refine ⟨.thenDo ?_ effect,ok⟩
      exact .grow (fun _ _ live => live)

end Ecma262.Runtime.InvariantAudit.Callable

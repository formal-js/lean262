module

public import Ecma262.Runtime.Tail.Resources.MixedArguments

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open EnvironmentRecords (store at_store)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {fn obj it : ObjectId}
  {id : EnvId} {s : FunctionSlots} {recv : Value} {δ : Dispatch}
local notation "machine" => ecmaDispatch initial opts host policy

structure Strict (s : FunctionSlots) : Prop where
  mode : s.thisMode = .strict
  strict : s.strict = true
  ordinary : s.classConstructor = false
  sync : s.asynchronous = false
  field : s.fieldInitializerName = none
  goal : s.code.symbol = some .FunctionBody

def raw (fn : ObjectId) (s : FunctionSlots) := FunctionEnv.create fn false s.scope none

def bound (fn : ObjectId) (s : FunctionSlots) (recv : Value) :=
  {raw fn s with thisBinding := .initialized recv}

def entry (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId) :=
  {store h id (.function (raw fn s)) with contexts := context r fn s id :: h.contexts}

def boundHeap (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (recv : Value) :=
  store (entry h r fn s id) id (.function (bound fn s recv))

theorem binds (shape : Strict s) :
    Exact δ (entry h r fn s id) (ordinaryCallBindThis (context r fn s id) s.thisMode recv)
      (boundHeap h r fn s id recv) () := by
  intro last result
  rw [shape.mode]
  change Runs δ _ (Program.bind (required (some id)) (fun x =>
    Program.bind (bindThisValue x recv) (fun _ => .done ()))) _ _ ↔ _
  simp only [EnvironmentRecords.required_iff,Option.some.injEq,exists_eq_left']
  have env : (entry h r fn s id).envs id = some (.function (raw fn s)) := at_store
  rw [Conventions.steps_iff]
  simp only [EnvironmentRecords.bind_this_iff env,raw,FunctionEnv.create,
    Bool.false_eq_true,ite_false,true_and,reduceCtorEq,exists_false,false_and,or_false]
  simp only [exists_and_left,exists_eq_left,and_assoc]
  exact ArrayInstances.done_iff

def argKind := BindingKind.immutableBinding false

def waiting (fn : ObjectId) (s : FunctionSlots) (recv : Value) : FunctionEnv :=
  let e := bound fn s recv
  {e with toDeclarative := e.toDeclarative.put (lit "arguments") (some ⟨argKind,none⟩)}

def initialized (fn : ObjectId) (s : FunctionSlots) (recv : Value) (obj : ObjectId) :=
  let e := waiting fn s recv
  {e with toDeclarative := e.toDeclarative.put (lit "arguments") (some ⟨argKind,some (.object obj)⟩)}

def argumentHeap (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (recv : Value) (obj : ObjectId) :=
  let start := withArgs (boundHeap h r fn s id recv) r obj
  store (store start id (.function (waiting fn s recv))) id
    (.function (initialized fn s recv obj))

theorem names (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId)
    (recv : Value) (obj : ObjectId) :
    Exact δ (withArgs (boundHeap h r fn s id recv) r obj) (do
      createBinding id (lit "arguments") argKind
      initializeBinding id (lit "arguments") (.object obj))
      (argumentHeap h r fn s id recv obj) () := by
  let start := withArgs (boundHeap h r fn s id recv) r obj
  let mid := store start id (.function (waiting fn s recv))
  have create : Exact δ start (createBinding id (lit "arguments") argKind) mid () := by
    intro last out
    exact EnvironmentRecords.Container.create_iff (c := .function (bound fn s recv))
      (d := (bound fn s recv).toDeclarative) (h := start) at_store trivial rfl
  apply Exact.bind create
  intro last out
  exact EnvironmentRecords.Container.initialize_iff (c := .function (waiting fn s recv))
    (d := (waiting fn s recv).toDeclarative) (h := mid) (k := argKind) at_store trivial rfl

def populate (r : Realm) : Program Unit := do
  let id ← required (← currentContext).lexical
  let obj ← createUnmappedArgumentsObject r []
  createBinding id (lit "arguments") argKind
  initializeBinding id (lit "arguments") (.object obj)
  bindParameters r [] [] id false true
  setLexicalEnvironment (some id)
  return ()

theorem fdi (shape : Strict s) (body : BodyCode)
    (vars : body.variables = []) (lex : body.lexical = []) (legacy : body.legacySites = []) :
    functionDeclarationInstantiation r fn s ⟨[],body⟩ [] = populate r := by
  simp only [functionDeclarationInstantiation,shape.mode,shape.strict,vars,lex,legacy]
  rfl

def ready (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId)
    (recv : Value) (obj it : ObjectId) : Heap :=
  let frame' : GeneratorFrame :=
    ⟨{realm := r,generator := some it,origin := s.origin},fun _ => listIteratorBody r []⟩
  ((argumentHeap h r fn s id recv obj).set it (CallableAudit.iteratorCell r)).storeFrame it
    (some frame')

theorem populate_run (free : h.objects obj = none)
    (next : (withArgs h r obj).objects it = none) (fresh : h.generators it = none) :
    Runs machine (boundHeap h r fn s id recv) (populate r)
      (ready h r fn s id recv obj it) (.ok ()) := by
  simp only [populate,Bind.bind]
  refine EnvironmentRecords.context_iff.mpr ⟨context r fn s id,rfl,?_⟩
  refine EnvironmentRecords.required_iff.mpr ⟨id,rfl,?_⟩
  let start := boundHeap h r fn s id recv
  have args : Runs machine start (createUnmappedArgumentsObject r [])
      (withArgs start r obj) (.ok obj) := unmapped.mpr ⟨obj,free,rfl,rfl⟩
  refine Conventions.steps_iff.mpr ⟨_,_,args,?_⟩
  have bind := (names (δ := machine) h r fn s id recv obj).run
  have stage : Runs machine (argumentHeap h r fn s id recv obj) (do
      bindParameters r [] [] id false true
      setLexicalEnvironment (some id)
      return ()) (ready h r fn s id recv obj it) (.ok ()) := by
    refine .step (.alloc next) (.step .contexts (.step .resolve ?_))
    refine .step .contexts (.step .replaceContexts ?_)
    refine .step .contexts (.step .replaceContexts (.saveGenerator fresh ?_))
    exact .step .replaceContexts (.step .contexts (.step .replaceTop .done))
  have both := (Conventions.steps_iff (k := fun _ : Unit => do
    bindParameters r [] [] id false true
    setLexicalEnvironment (some id)
    return ())).mpr ⟨_,_,bind,stage⟩
  simp only [Bind.bind,Program.bind_assoc] at both
  exact both
end Ecma262.Runtime.Tail.Resources.Mixed

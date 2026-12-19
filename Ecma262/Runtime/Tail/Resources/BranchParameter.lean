module

public import Ecma262.Runtime.Tail.Resources.BranchIterator

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open EnvironmentRecords (store at_store)
open InvariantAudit.Callable (context)
open CallableAudit (frame Concise)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {g obj fn : ObjectId}
  {ctx : ExecutionContext} {v : Value} {id : EnvId} {s : FunctionSlots}
  {δ : Dispatch}
local notation "machine" => ecmaDispatch initial opts host policy

def keyX := lit "x"
def keyF := lit "F"
def param : Parameter := .mk keyX none false
def kind := BindingKind.mutableBinding false

def raw (fn : ObjectId) (s : FunctionSlots) :=
  FunctionEnv.create fn (s.thisMode == .lexical) s.scope none

def vacant (fn : ObjectId) (s : FunctionSlots) :=
  let e := raw fn s
  {e with toDeclarative := e.toDeclarative.put keyX (some ⟨kind,none⟩)}

def filled (fn : ObjectId) (s : FunctionSlots) (v : Value) :=
  let e := vacant fn s
  {e with toDeclarative := e.toDeclarative.put keyX (some ⟨kind,some v⟩)}

def registered (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId) :=
  store (frame h r fn s id) id (.function (vacant fn s))

def init (h : Heap) (fn : ObjectId) (s : FunctionSlots) (id : EnvId) (v : Value) :=
  store h id (.function (filled fn s v))

def begin (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g : ObjectId) (v : Value) :=
  listStart (registered h r fn s id) r (context r fn s id) v g

def ready (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId)
    (g obj : ObjectId) (v : Value) :=
  init (spent (begin h r fn s id g v) r (context r fn s id) v g obj) fn s id v

theorem prepare (top : h.contexts.head? = some ctx) (here : h.envs id = some (.function (vacant fn s))) :
    Runs δ h (Destructuring.prepare r true (some id) (param.target.denote r)) h
      (.ok (some (.ref ⟨.binding id keyX,true⟩))) := by
  have lookup : Runs δ h (resolveBinding keyX true (some id)) h
      (.ok ⟨.binding id keyX,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr ⟨ctx,id,top,rfl,.found here .done⟩
  exact lookup.bind_normal .done

theorem write (here : h.envs id = some (.function (vacant fn s))) :
    Runs δ h (do
      let value ← Destructuring.defaultValue r ((IR.PatElement.mk param.target param.initializer).denote r) v
      Destructuring.store r (some id) (param.target.denote r) (some (.ref ⟨.binding id keyX,true⟩)) value)
      (init h fn s id v) (.ok ()) := by
  have check : Destructuring.defaultValue r ((IR.PatElement.mk param.target param.initializer).denote r) v =
      .done v := by cases v <;> rfl
  rw [check]
  exact (EnvironmentRecords.Container.initialize_iff (c := .function (vacant fn s))
    (d := (vacant fn s).toDeclarative) (k := kind) (n := keyX) (v := v)
    here trivial rfl).mpr ⟨rfl,rfl⟩

theorem parameter (top : h.contexts.head? = some ctx) (live : h.envs id = some (.function (vacant fn s)))
    (take : Runs δ h (Destructuring.stepValue r (record r g)) f (.ok (record r g,.ok v)))
    (kept : f.envs id = some (.function (vacant fn s))) :
    Runs δ h (initializeParameter r (some id) true (record r g) param)
      (init f fn s id v) (.ok (record r g,.ok ())) := by
  exact (prepare top live).capture.bind_normal
    (take.bind_normal ((write (r := r) (v := v) kept).capture.bind_normal .done))

theorem Next.preserves (code : Next r h) (same : f.objects r.generatorNext = h.objects r.generatorNext) :
    Next r f := by
  obtain ⟨_,live,rest⟩ := code.live
  exact ⟨_,same.trans live,rest⟩

theorem Next.other (code : Next r h) (free : h.objects g = none) : r.generatorNext ≠ g := by
  obtain ⟨_,live,_⟩ := code.live
  rintro rfl
  rw [free] at live
  contradiction

structure Space (h : Heap) (id : EnvId) (g obj : ObjectId) : Prop where
  env : h.envs id = none
  generator : h.objects g = none
  clear : h.generators g = none
  result : h.objects obj = none
  different : obj ≠ g

theorem parameter_run (code : Next r h) (room : Space h id g obj) :
    Runs machine (registered h r fn s id) (bindParameters r [param] [v] id false true)
      (ready h r fn s id g obj v) (.ok ()) := by
  let m := begin h r fn s id g v
  let last := spent m r (context r fn s id) v g obj
  have top : m.contexts.head? = some (context r fn s id) := rfl
  have made : Runs machine (registered h r fn s id) (createListIteratorRecord r [v]) m
      (.ok (record r g)) := make_list (ctx := context r fn s id) rfl room.generator room.clear
  have lookup : Next r m := code.preserves (Heap.get_other _ _ _ _ (code.other room.generator))
  have saved : m.generators g =
      some (GeneratorFunctions.frame (GeneratorAudit.blank (context r fn s id)) g
        (listIteratorBody r [v])) := by
    simp only [m,begin,listStart,GeneratorAudit.installedFrame,Heap.storeFrame,ite_true]
  have free : m.objects obj = none := (Heap.get_other _ _ _ _ room.different).trans room.result
  have read : Runs machine m (Destructuring.stepValue r (record r g)) last
      (.ok (record r g,.ok v)) := step lookup (Heap.get_set ..) saved free
  have p := parameter (fn := fn) (s := s) (id := id) top at_store read at_store
  simp only [bindParameters,List.forIn_cons,List.forIn_nil,Bind.bind,Program.bind_assoc]
  exact made.bind_normal (p.bind_normal .done)

def code (stmt : Statement) : FunctionCode := ⟨[param],{run := stmt}⟩

def declare (r : Realm) (id : EnvId) : Program Unit := do
  for n in [keyX] do
    unless ← hasBinding r (← readEnv id) n do
      createBinding id n kind
      if false then initializeBinding id n .undefined

def instantiate (r : Realm) (v : Value) : Program Unit := do
  let id ← required (← currentContext).lexical
  declare r id
  bindParameters r [param] [v] id false true
  setLexicalEnvironment (some id)
  return ()

theorem decl :
    Runs δ (frame h r fn s id) (declare r id) (registered h r fn s id) (.ok ()) := by
  have create : Runs δ (frame h r fn s id) (createBinding id keyX kind)
      (registered h r fn s id) (.ok ()) :=
    (EnvironmentRecords.Container.create_iff (c := .function (raw fn s))
      (h := frame h r fn s id) (i := id) (d := (raw fn s).toDeclarative) at_store trivial rfl).mpr ⟨rfl,rfl⟩
  have env : (frame h r fn s id).envs id = some (.function (raw fn s)) := at_store
  simp only [declare,List.forIn_cons,List.forIn_nil,Bind.bind,Program.bind_assoc,
    EnvironmentRecords.read_at env]
  rw [show hasBinding r (.function (raw fn s)) keyX = .done false from rfl]
  simp only [Program.done,Program.bind,Bool.false_eq_true,↓reduceIte]
  rw [Program.bind_assoc]
  exact create.bind_normal .done

theorem form (shape : Concise s) (stmt : Statement) :
    functionDeclarationInstantiation r fn s (code stmt) [v] = instantiate r v := by
  simp only [functionDeclarationInstantiation,shape.lexical,shape.strict,code,instantiate,declare,Bind.bind,Program.bind_assoc]
  rfl

theorem setup (shape : Concise s) (intrinsic : Next r h) (room : Space h id g obj)
    (stmt : Statement) :
    Runs machine (frame h r fn s id) (functionDeclarationInstantiation r fn s (code stmt) [v])
      (ready h r fn s id g obj v) (.ok ()) := by
  rw [form shape]
  simp only [instantiate,Bind.bind]
  refine EnvironmentRecords.context_iff.mpr ⟨context r fn s id,rfl,?_⟩
  refine EnvironmentRecords.required_iff.mpr ⟨id,rfl,?_⟩
  refine (decl (h := h) (fn := fn) (s := s)).bind_normal ?_
  refine (parameter_run intrinsic room).bind_normal ?_
  exact .step .contexts (.step .replaceTop .done)

end Ecma262.Runtime.Tail.Resources.Branch

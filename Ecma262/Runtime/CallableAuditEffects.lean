module

public import Ecma262.Runtime.CallableAuditExecution

@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {slots : FunctionSlots} {args : List Value} {id : EnvId} {body : Statement}
  {result : Outcome Value}

theorem get_body (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code body))
    (path : Path D h k i (some ⟨.accessor (some fn) s,e,b⟩)) :
    Runs D h (invoke i (.get k recv)) f result ↔
      ExecutesBody D h home fn slots [] body f result :=
  (getter path ((callable_some _ _).mpr ⟨_,found,active⟩)).trans (invoked shape found tag realm compiled)

theorem set_body {out : Outcome Bool} (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code body))
    (path : Path D h k i (some ⟨.accessor g (some fn),e,b⟩)) :
    Runs D h (invoke i (.set k v recv)) f out ↔
      ∃ result, ExecutesBody D h home fn slots [v] body f result ∧ out = reply result := by
  simp only [setter path ((callable_some _ _).mpr ⟨_,found,active⟩),invoked shape found tag realm compiled]

theorem setup_fresh {it : ObjectId} (free : h.objects it = none) :
    Callable.Extends h (afterSetup h home fn slots args id it) := by
  intro i t hit
  exact Callable.Extends.alloc (h := frame h home fn slots id) free (iteratorCell home) _ _ hit

/-- No constraint on the environment or iterator after executing
arbitrary code. The heap effects before the body are proved directly.
For history soundness, the code contributes its own store effects. -/
theorem Callback.of_body (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code body))
    (effect : ∀ id it, h.envs id = none → h.objects it = none → h.generators it = none →
      let before := afterSetup h home fn slots args id it
      ∀ last out, Runs D before (exposeThrow home (finish body)) last out →
        Inherited.Change before last ∧ Callable.Published out) :
    Callback r D h fn recv args := by
  have live := (callable_some _ _).mpr ⟨_,found,active⟩
  refine ⟨live,?_⟩
  intro f out exec
  have ran := (application_iff live).mp exec
  have actual : ∀ last ans, Runs D h (invoke fn (.call recv args)) last ans →
      Inherited.Change h last ∧ Callable.Published ans := by
    intro last ans call
    obtain ⟨id,it,fin,fresh,free,unused,run,rfl⟩ := (invoked shape found tag realm compiled).mp call
    obtain ⟨move,ok⟩ := effect id it fresh free unused fin ans run
    refine ⟨Inherited.Change.trans (Inherited.Change.trans ?_ move) ?_,ok⟩
    · exact .grow (setup_fresh free)
    exact .grow (fun _ _ eq => eq)
  cases out with
  | ok => exact actual _ _ (BufferConstructors.exposed_ok.mp ran)
  | error =>
    obtain ⟨_,raw,call,pub⟩ := CollectionAbrupt.expose_error.mp ran
    obtain ⟨move,ok⟩ := actual _ _ call
    cases raw with
    | returned | fault => contradiction
    | thrown => obtain ⟨rfl,rfl⟩ := pub;exact ⟨move,True.intro⟩

/-- A pure return still allocates the function environment and creates
the suspended iterator of received arguments. -/
def returned (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (id : EnvId) (it : ObjectId) : Heap :=
  {afterSetup h home fn slots args id it with contexts := h.contexts}

def FreshResult (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (f : Heap) : Prop :=
  ∃ id it, h.envs id = none ∧ h.objects it = none ∧ h.generators it = none ∧
    f = returned h home fn slots args id it

theorem returned_iff (val : Value) :
    ExecutesBody δ h home fn slots args (.done (.returnValue val)) f result ↔
      FreshResult h home fn slots args f ∧ result = .ok val := by
  constructor
  · rintro ⟨id,it,_,fresh,free,unused,run,rfl⟩
    cases run; exact ⟨⟨id,it,fresh,free,unused,rfl⟩,rfl⟩
  rintro ⟨⟨id,it,fresh,free,unused,rfl⟩,rfl⟩
  exact ⟨id,it,_,fresh,free,unused,.done,rfl⟩

theorem get_constant {val : Value} (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code (.done (.returnValue val))))
    (path : Path D h k i (some ⟨.accessor (some fn) s,e,b⟩)) :
    Runs D h (invoke i (.get k recv)) f result ↔
      FreshResult h home fn slots [] f ∧ result = .ok val :=
  (get_body shape found active tag realm compiled path).trans (returned_iff _)

theorem set_constant {val : Value} {out : Outcome Bool} (shape : Concise slots)
    (found : h.objects fn = some c) (active : c.callable = true) (tag : c.flavor = .function slots)
    (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code (.done (.returnValue val))))
    (path : Path D h k i (some ⟨.accessor g (some fn),e,b⟩)) :
    Runs D h (invoke i (.set k v recv)) f out ↔ FreshResult h home fn slots [v] f ∧ out = .ok true := by
  rw [set_body shape found active tag realm compiled path]
  simp only [returned_iff]
  constructor
  · rintro ⟨_,⟨fresh,rfl⟩,rfl⟩;exact ⟨fresh,rfl⟩
  rintro ⟨fresh,rfl⟩;exact ⟨_,⟨fresh,rfl⟩,rfl⟩

end Ecma262.Runtime.CallableAudit

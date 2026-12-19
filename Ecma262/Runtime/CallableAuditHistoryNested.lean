module

public import Ecma262.Runtime.CallableAuditHistorySteps

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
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

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

variable {trace : List Invocation} {origin : Heap}

theorem derive (initial : Targets opts P origin) (previous : Move origin h)
    (run : Trace r D (fun _ => False) h trace f)
    (inputs : ∀ step ∈ trace, Inputs opts P origin step.event) :
    Restored h f ∧ ∀ step ∈ trace, CallableAudit.Scope P r D step := by
  induction run with
  | nil => exact ⟨.refl _,by simp⟩
  | @cons step tail finish executed _ ih =>
    obtain ⟨start,after,ev⟩ := step
    cases ev with
    | answer i m out =>
      obtain ⟨mem,ok⟩ := inputs _ (.head _)
      have ran := executed.resolve_right (fun no => no)
      obtain ⟨safe,scope⟩ := Supported.safe (r := r) (host := host) (policy := policy)
        (m := m) (ans := out) (f := after) initial mem previous ok
      obtain ⟨first,_⟩ := safe.expose (home := Callable.caller r start.contexts) (ans := out)
        (f := after) ran.1.2.2
      obtain ⟨rest,verified⟩ := ih (previous.trans first.toMove)
        (fun _ mem => inputs _ (.tail _ mem))
      refine ⟨first.trans rest,?_⟩
      intro step mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact scope
      exact verified _ later

/-- ECMA-262 §6.1.7.3 on mixed finite histories, including repeated
getter and setter entry. All dependency information is supplied once
on the initial heap. Access to a missing or shadowed property can
switch branches at later occurrences of the same method. -/
theorem histories (run : Trace r D (fun _ => False) h trace f)
    (inputs : ∀ step ∈ trace, Inputs opts P h step.event)
    (targets : Targets opts P h) (ledger : Tracked P seen h) :
    Inherited.Result D seen h trace f ∧
      Tracked P ((trace.map Invocation.event).foldl advance seen) f ∧
      Restored h f ∧ ∀ fn, Plan opts h fn → Plan opts f fn := by
  obtain ⟨restored,scope⟩ := derive targets (.refl _) run inputs
  obtain ⟨result,next⟩ := CallableAudit.histories run scope targets ledger
  exact ⟨result,next,restored,fun _ pl => pl.later restored.toMove⟩

theorem ecma_histories (run : Trace r D (fun _ => False) h trace f)
    (inputs : ∀ step ∈ trace, Inputs opts P h step.event)
    (targets : Targets opts P h) :
    Inherited.Result D initial h trace f ∧ Restored h f ∧
      (∀ fn, Plan opts h fn → Plan opts f fn) ∧
      ∀ t u, P t → f.objects t = some u → MethodTable r opts D f t u (fun _ => False) := by
  obtain ⟨result,_,restored,plans⟩ := Nested.histories run inputs targets
    (seen := initial) (fun _ => .inl rfl)
  exact ⟨result,restored,plans,
    fun _ _ mem live => Callable.table live ((result.move.targets targets).atObject mem live).1⟩

end Ecma262.Runtime.CallableAudit.Nested

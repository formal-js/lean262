module

public import Ecma262.Runtime.CallableAudit.RevoEffects

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Revocation
open Invariants InvariantAudit InvariantAudit.Inherited Nested Traps
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy
variable {rev : ObjectId} {rc pc : Cell} {owner : Realm} {args : List Value}
    {recv : Value} {q : Attempt α} {ans : Outcome α}

variable {id : EnvId} {it holder : ObjectId} {slots : FunctionSlots}
    {outer : FunctionEnv} {name : JSString} {rhs : Evaluation} {result : Outcome Value}
    {obj : Cell} {home : Realm} {s : Accessor} {e b : Bool}

def cascade (home : Realm) (name : JSString) (rhs : Evaluation) : Evaluation :=
  asValue (logicalExpression home (member home name) .or rhs)

def returns (home : Realm) (expr : Evaluation) := returnStatement home (some expr)

/-- Reading the left operand invokes the revoker as an accessor.
The value is undefined, so the right operand will execute with both
the proxy and the one-shot function already cleared. -/
theorem read_revoker (armed : Armed h p t u rev pc rc)
    (keep : Callable.Extends h mid) (cap : Captured mid holder)
    (path : Path D mid (.str name) holder (some ⟨.accessor (some rev) s,e,b⟩)) :
    Exact D mid (evalValue home (member home name))
      (ProxyAudit.cleared mid rev p rc pc) .undefined := by
  have read : Exact D mid (invoke holder (.get (.str name) (.object holder)))
      (ProxyAudit.cleared mid rev p rc pc) .undefined := by
    intro final out
    rw [CallableAudit.get path]
    exact armed.run keep final out
  intro final out
  unfold evalValue
  simp only [Bind.bind,ProxyAudit.exact_bind (cap.member (δ := D) (home := home) (name := name))]
  change Runs D mid (Program.bind ((invoke holder (.get (.str name) (.object holder))).bind
    (fun v => Program.done (v,field holder name))) (fun pair => .done pair.1)) final out ↔ _
  rw [Program.bind_assoc,ProxyAudit.exact_bind read]
  exact ArrayInstances.done_iff

theorem before_right (lhs : Exact δ h (evalValue home (member home name)) mid .undefined) :
    Runs δ h (finish (returns home (cascade home name rhs))) f result ↔
      Runs δ mid (finish (returns home rhs)) f result := by
  have reduced (expr : Evaluation) : finish (returns home expr) =
      Program.bind (evalValue home expr) (fun v => .done v) := by
    simp only [finish,returns,returnStatement,Bind.bind,Program.bind_assoc]
    rfl
  rw [reduced,reduced]
  change Runs δ h (Program.bind
    (Program.bind (Program.bind (logicalExpression home (member home name) .or rhs)
      (fun v => Program.done (Operand.value v))) (getValue home)) _) _ _ ↔ _
  simp only [logicalExpression,Bind.bind,Program.bind_assoc,ProxyAudit.exact_bind lhs]
  change Runs δ mid (Program.bind (evalValue home rhs) (fun v => .done v)) _ _ ↔ _
  rfl

theorem unwind (lhs : Exact δ h (evalValue home (member home name)) mid .undefined) :
    Runs δ h (exposeThrow home (finish (returns home (cascade home name rhs)))) f result ↔
      Runs δ mid (exposeThrow home (finish (returns home rhs))) f result := by
  cases result with
  | ok => simp only [BufferConstructors.exposed_ok,before_right lhs]
  | error => simp only [CollectionAbrupt.expose_error,before_right lhs]

/-- All effects on the right side, including abrupt completions,
are those of the original execution in the already-revoked heap. -/
def Continues (δ : Dispatch) (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (rev p : ObjectId) (rc pc : Cell) (rhs : Evaluation)
    (f : Heap) (result : Outcome Value) : Prop :=
  ∃ id it last, h.envs id = none ∧ h.objects it = none ∧ h.generators it = none ∧
    Runs δ (ProxyAudit.cleared (afterSetup h home fn slots args id it) rev p rc pc)
      (exposeThrow home (finish (returns home rhs))) last result ∧ f = {last with contexts := h.contexts}

structure Arrow (opts : ScriptSyntax.Options) (h : Heap) (p t u rev fn : ObjectId)
    (pc rc : Cell) (home : Realm) (slots : FunctionSlots) (holder : ObjectId)
    (name : JSString) (rhs : Evaluation) : Prop where
  armed : Armed h p t u rev pc rc
  function : ∃ c, h.objects fn = some c ∧ c.callable = true ∧
    c.flavor = .function slots ∧ c.realm = some home
  concise : Concise slots
  compiled : compileFunction home slots opts =
    .ok (code (returns home (cascade home name rhs)))
  captured : ∃ outer, h.envs slots.scope = some (.function outer) ∧
    outer.thisBinding = .initialized (.object holder)
  getter : ∃ c s e b, h.objects holder = some c ∧ Callable.Kind opts c ∧
    c.base.own (.str name) = some ⟨.accessor (some rev) s,e,b⟩

variable {arrow : Arrow opts h p t u rev fn pc rc home slots holder name rhs}

theorem Arrow.call_iff (arrow : Arrow opts h p t u rev fn pc rc home slots holder name rhs) :
    Runs D h (invoke fn (.call recv args)) f result ↔
      Continues D h home fn slots args rev p rc pc rhs f result := by
  obtain ⟨_,found,_,tag,realm⟩ := arrow.function
  obtain ⟨_,outside,bound⟩ := arrow.captured
  obtain ⟨obj,s,e,b,live,kind,own⟩ := arrow.getter
  have run (id it) (fresh : h.envs id = none) (free : h.objects it = none) :
      let start := afterSetup h home fn slots args id it
      Exact D start (evalValue home (member home name)) (ProxyAudit.cleared start rev p rc pc) .undefined :=
    read_revoker arrow.armed (setup_fresh free) (.setup arrow.concise fresh outside bound)
      (.hit (.of_kind (setup_fresh free _ _ live) kind) own)
  rw [invoked arrow.concise found tag realm arrow.compiled]
  constructor
  · rintro ⟨id,it,last,fresh,free,unused,step,rfl⟩
    exact ⟨id,it,_,fresh,free,unused,(unwind (run id it fresh free)).mp step,rfl⟩
  rintro ⟨id,it,last,fresh,free,unused,step,rfl⟩
  exact ⟨id,it,_,fresh,free,unused,(unwind (run id it fresh free)).mpr step,rfl⟩

end Ecma262.Runtime.CallableAudit.Revocation

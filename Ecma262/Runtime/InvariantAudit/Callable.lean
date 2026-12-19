module

public import Ecma262.Runtime.InvariantAudit.CallableConstruct

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

/-- A family check on the initial function slots only. A class call
cannot enter the body. A constant arrow does enter it and creates the
suspended list iterator for its arguments. -/
inductive Simple (slots : FunctionSlots) (code : FunctionCode) : Prop where
  | classCall (isClass : slots.classConstructor = true)
  | concise (ordinary : slots.classConstructor = false) (lexical : slots.thisMode = .lexical)
      (strict : slots.strict = true) (field : slots.fieldInitializerName = none)
      (async : slots.asynchronous = false) (symbol : slots.code.symbol = some .ConciseBody)
      (len : slots.code.children.length = 1) (v : Value)
      (result : code = ⟨[],{run := .done (.returnValue v)}⟩)

theorem Simple.framed (p : Simple slots code) (recv : Value) (args : List Value) :
    Framed P δ h (ordinaryCall home o slots code recv args) := by
  cases p with
  | classCall ok => exact class_call ok code recv args
  | concise a b c d e i j v result =>
    rw [result]; exact concise_call a b c d e i j v recv args

def SimpleCalls (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (h : Heap) :=
  ∀ i u s home code, P i → h.objects i = some u → u.flavor = .function s →
    u.realm = some home → compileFunction home s opts = .ok code → Simple s code

theorem SimpleCalls.move (p : SimpleCalls opts P h) (z : Zone opts P h)
    (change : Move opts P h f) : SimpleCalls opts P f := by
  intro i u s home code mem live kind realm compiled
  obtain ⟨cell,old,_⟩ := z i mem
  obtain ⟨_,next,_⟩ := change.existing _ _ old
  rw [live] at next;cases next; exact p _ _ s home code mem old kind realm compiled

def NoConstruct (ev : Observation) : Prop :=
  match ev with
  | .answer _ (.construct ..) _ => False
  | _ => True

theorem SimpleCalls.scope (step : Invocation) (p : SimpleCalls opts P step.before)
    (z : Zone opts P step.before) (exec : realized r (engine r opts host sort) step)
    (inputs : scopedStep P step) (nc : NoConstruct step.event) :
    Scoped P (engine r opts host sort) step := by
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer i method result =>
    obtain ⟨mem,valid,scope⟩ := inputs
    refine ⟨mem,valid,scope,?_⟩
    intro notCommon
    cases method <;> try exact (notCommon True.intro).elim
    case construct => contradiction
    case call recv args =>
      obtain ⟨_,⟨cell,live,active⟩,_⟩ := exec.1
      cases (z.atObject mem live).1 with
      | plain plain =>
        have yes : cell.callable = true := active
        simp [plain.noCall] at yes
      | function kind _ ready =>
        obtain ⟨home,code,realm,compiled⟩ := ready
        exact (permit_call live kind realm compiled recv args).mpr
          ((p _ _ _ _ _ mem live kind realm compiled).framed recv args)

private theorem permissions {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ScopedTrace P trace) (zone : Zone opts P h) (simple : SimpleCalls opts P h)
    (ops : ∀ step ∈ trace, NoConstruct step.event) :
    ∀ step ∈ trace, Scoped P (engine r opts host sort) step := by
  induction run with
  | nil => simp
  | @cons step tail finish head _ ih =>
    have exec := head.resolve_right id
    have scope := simple.scope step zone exec (safe _ (.head _)) (ops _ (.head _))
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact scope
    have move := (checked step exec scope zone (seen := initial) (fun _ => .inl rfl)).move
    exact ih (fun _ m => safe _ (.tail _ m)) move.next (simple.move zone move)
      (fun _ m => ops _ (.tail _ m)) _ mem

/-- Arbitrarily interleaved call and property histories with no semantic
frame premise about calls. The general ecma_histories also allows
[[Construct]] and user code under an explicit condition on its effects. -/
theorem simple_histories {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ScopedTrace P trace) (zone : Zone opts P h) (simple : SimpleCalls opts P h)
    (ops : ∀ step ∈ trace, NoConstruct step.event) :
    Conforms opts P (engine r opts host sort) initial h trace f ∧
      ∀ t u, P t → f.objects t = some u →
        MethodTable r opts (engine r opts host sort) f t u (fun _ => False) :=
  ecma_histories zone run (permissions run safe zone simple ops)

end Ecma262.Runtime.InvariantAudit.Callable

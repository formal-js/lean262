module

public import Ecma262.Runtime.Tail.Resources.TerminalsStrict

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked)
open Effects (Target)
open InvariantAudit.Callable (context)
open CallableAudit (code afterSetup finish)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- This sufficient condition protects a caller's existing environment
records while permitting allocation of new ones and changes to objects.
A narrower hypothesis on resources alone suffices for disposal below. -/
def Keeps (h f : Heap) := ∀ {i e}, h.envs i = some e → f.envs i = some e

structure Preserves (δ : Dispatch) (h : Heap) (p : Program α) : Prop where
  shift : Flex δ h p
  records : ∀ {f out}, Runs δ h p f out → Keeps h f

structure Callee (δ : Dispatch) (h : Heap) (x : Target) : Prop extends Terminal δ h x where
  records : ∀ {f out}, Runs δ h x.invoke f out → Keeps h f

variable {δ : Dispatch} {h m f : Heap} {p : Program α} {k : α → Program β}
  {r : Realm} {stmt : Statement} {id : EnvId} {s : FunctionSlots} {fn it : ObjectId}
  {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv : Value} {body : Statement}
local notation "machine" => ecmaDispatch initial opts host policy

theorem Keeps.trans (first : Keeps h m) (next : Keeps m f) : Keeps h f :=
  fun old => next (first old)

theorem Preserves.endWith (res : Outcome α) : Preserves δ h (.endWith res) := by
  refine ⟨.of_stable (.finish _),?_⟩
  intro f out work
  cases work
  exact fun e => e

theorem Preserves.bind (ok : Preserves δ h p)
    (next : ∀ {m x}, Runs δ h p m (.ok x) → Preserves δ m (k x)) :
    Preserves δ h (Program.bind p k) := by
  refine ⟨ok.shift.bind (fun first => (next first).shift),?_⟩
  intro f out run
  rcases Conventions.question_iff.mp run with ⟨m,x,first,last⟩|⟨_,bad,_⟩
  · exact Keeps.trans (m := m) (ok.records first) ((next first).records last)
  · exact ok.records bad

theorem Preserves.capture (ok : Preserves δ h p) : Preserves δ h p.capture := by
  refine ⟨ok.shift.capture,?_⟩
  intro f out run
  obtain ⟨_,_,raw⟩ := ArgumentAudit.captured run
  exact ok.records raw

theorem Preserves.expose (ok : Preserves δ h p) (r : Realm) :
    Preserves δ h (exposeThrow r p) := by
  refine ⟨ok.shift.expose r,?_⟩
  intro f out work
  cases out with
  | ok => exact ok.records (BufferConstructors.exposed_ok.mp work)
  | error =>
    obtain ⟨m,raw,run,last⟩ := CollectionAbrupt.expose_error.mp work
    cases raw with
    | fault =>
      obtain ⟨id,_,rfl,_⟩ := last
      exact ok.records run
    | _ =>
      obtain ⟨rfl,_⟩ := last
      exact ok.records run

theorem Preserves.allocate (cell : Cell) : Preserves δ h (alloc cell) := by
  constructor
  · intro ys f out eq work
    obtain ⟨obj,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp work
    exact ⟨ys,eq,.step (.alloc free) .done⟩
  · intro f out work
    obtain ⟨obj,_,rfl,_⟩ := ArrayInstances.alloc_iff.mp work
    exact fun e => e

theorem Preserves.thrown (r : Realm) (e : Abrupt) : Preserves δ h (thrownValue r e) := by
  cases e with
  | fault => exact (allocate _).bind (fun _ => endWith _)
  | _ => exact endWith _

theorem Preserves.handle (ok : Preserves δ h stmt) (r : Realm) :
    Preserves δ h (completed r stmt) := by
  unfold completed
  apply ok.capture.bind
  intro m ans _
  rcases ans with (_|_|_)|_
  all_goals first | exact endWith _ | exact (thrown _ _).bind (fun _ => endWith _)

theorem Preserves.returned {eval : Evaluation} (ok : Preserves δ h (evalValue r eval)) :
    Preserves δ h (returnStatement r (some eval)) :=
  ok.bind (fun _ => endWith _)

theorem keepFresh (empty : h.envs id = none) :
    Keeps h (afterSetup h r fn s args id it) := by
  intro i e seen
  have diff : i ≠ id := by rintro rfl;rw [empty] at seen;contradiction
  exact (EnvironmentRecords.elsewhere diff).trans seen

theorem Linked.protects (link : Linked h opts fn r s (code body)) (shape : CallableAudit.Concise s)
    (safe : ∀ xs id it, h.envs id = none → h.objects it = none → h.generators it = none →
      Preserves machine (afterSetup (stacked h xs) r fn s args id it) (finish body)) :
    Callee machine h ⟨fn,recv,args⟩ := by
  refine ⟨link.concise shape (fun xs i j a b c => (safe xs i j a b c).shift),?_⟩
  intro f out work
  obtain ⟨c,seen,kind,home,_⟩ := link.live
  obtain ⟨id,it,m,empty,free,gen,bodyRun,rfl⟩ :=
    (CallableAudit.invoked shape seen kind home link.translated).mp work
  intro i e present
  exact ((safe h.contexts id it empty free gen).expose r).records bodyRun
    (keepFresh (h := h) empty present)

end Ecma262.Runtime.Tail.Resources.Terminals

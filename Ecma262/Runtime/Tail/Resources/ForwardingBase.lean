module

public import Ecma262.Runtime.Tail.Resources.Effects
public import Ecma262.Runtime.Tail.Resources.Compact

@[expose] public section

/-! Transfer between arbitrary installed Function.prototype.call functions.
There is no list of callees in the compact program. A list of sites is used
only to specify and verify a run. Successive sites may be in distinct realms.
The last target can observe its caller's script, mutate the heap, suspend a
generator, or return an abrupt completion. -/
namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter)
open Effects (Target Request Mode push Route)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Site where
  realm : Realm
  fn : ObjectId

def Site.frame (a : Site) := active a.realm a.fn

def Site.live (a : Site) (h : Heap) :=
  WeakConstructors.Entry a.realm h a.fn .functionCall FunctionPrototype.Op.call.label 1 false

def owner (c : Cell) : Option Realm :=
  match c.flavor with
  | .builtin .functionCall => c.realm
  | _ => none

def endTarget (h : Heap) (x : Target) :=
  ∃ c, h.objects x.fn = some c ∧ c.callable = true ∧ owner c = none

def around (x : Target) : List Site → Target
  | [] => x
  | a :: more => (around x more).via a.fn

structure Ready (h : Heap) (sites : List Site) (x : Target) : Prop where
  calls : ∀ a ∈ sites, a.live h
  final : endTarget h x

def stacked (h : Heap) (xs : ContextStack) := {h with contexts := xs}

variable {a b : Site} {more : List Site} {x : Target} {h f : Heap} {δ : Dispatch}
  {c : Cell} {out : Outcome Value} {mode : Mode}

theorem Ready.head (ready : Ready h (a :: more) x) : a.live h :=
  ready.calls _ (List.mem_cons_self ..)

theorem Ready.tail (ready : Ready h (a :: more) x) : Ready h more x :=
  ⟨fun y m => ready.calls y (List.mem_cons_of_mem _ m),ready.final⟩

theorem Ready.stack (ready : Ready h more x) (xs : ContextStack) :
    Ready (stacked h xs) more x := ⟨fun a m => ⟨(ready.calls a m).live⟩,ready.final⟩

theorem Ready.live (ready : Ready h more x) :
    ∃ c, h.objects (around x more).fn = some c ∧ c.callable = true := by
  cases more with
  | nil =>
    obtain ⟨c,found,yes,_⟩ := ready.final
    exact ⟨c,found,yes⟩
  | cons =>
    obtain ⟨c,found,_,_,yes,_⟩ := ready.head.live
    exact ⟨c,found,yes⟩

theorem Site.visible (link : a.live h) : ∃ c, h.objects a.fn = some c ∧ owner c = some a.realm := by
  obtain ⟨c,found,realm,kind,_⟩ := link.live
  exact ⟨c,found,by simp [owner,kind,realm]⟩

def arguments (x : Target) :=
  Effects.forward x.recv (argument x.args 0) (.done x.args.tail)

def hop (x : Target) : Program (Target ⊕ Value) :=
  Program.bind (arguments x) fun
    | .inr v => .done (.inr v)
    | .inl req => do
      prepareForTailCall
      return .inl (← req.select)

/-- The outgoing program reads the target before and after the release.
Pushes are separate operations, so no new user code runs in between. -/
theorem hop_exact (a : Site) (x : Target) (found : h.objects x.fn = some c)
    (yes : c.callable = true) :
    Exact δ (enter h a.realm a.fn) (hop (x.via a.fn)) (enter h a.realm a.fn) (.inl x) := by
  let z : Route := ⟨a.fn,a.realm,x,a.realm,x.invoke⟩
  have ok := Route.transfer (δ := δ) z x found yes
  have same : z.loop.stage (x.via a.fn) = hop (x.via a.fn) := by
    simp only [z,Route.loop,Effects.Family.stage,Effects.calls,Route.body,Target.via,ite_true,
      hop,arguments]
    apply congrArg (Program.bind _)
    funext q
    cases q <;> rfl
  rw [same] at ok
  exact ok

def exit : Target ⊕ Value → Program Value
  | .inr v => .done v
  | .inl x => x.invoke

theorem source (x : Target) :
    functionCall x.recv (argument x.args 0) x.args.tail = Program.bind (hop x) exit := by
  rw [Effects.functionCall_eq,hop,Program.bind_assoc]
  apply congrArg (Program.bind (arguments x))
  funext q
  cases q with
  | inr => rfl
  | inl req =>
    simp only [Effects.resume,Bind.bind,Program.bind_assoc]
    exact congrArg (Program.bind prepareForTailCall) (funext (fun _ => (Effects.select_eq req).symm))

/-- A step has only the current callee realm and actual arguments. Every
forwarding transfer goes through the real release and callability checks.
When the target differs, use its actual [[Call]], with the caller's
exception boundary. -/
def step (mode : Mode) (current : Realm × Target) : Program ((Realm × Target) ⊕ Value) := do
  match ← hop current.2 with
  | .inr v => return .inr v
  | .inl y =>
    match owner (← read y.fn) with
    | none => return .inr (← exposeThrow current.1 y.invoke)
    | some r =>
      push mode (active r y.fn)
      return .inl (r,y)

def run (mode : Mode) (x : Target) : Program Value := do
  match owner (← read x.fn) with
  | none => x.invoke
  | some r =>
    withContext (active r x.fn) do
      let xs ← Program.issue .contexts
      Program.issue (.replaceContexts (mode.keep xs))
      Program.repeatFrom (r,x) (step mode)

end Ecma262.Runtime.Tail.Resources.Forwarding

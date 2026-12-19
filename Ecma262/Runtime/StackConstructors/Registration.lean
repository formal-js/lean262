module

public import Ecma262.Runtime.StackConstructors.Dispatch
public import Ecma262.Runtime.DeclarationAudit.Resource

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open ReferenceRecords CollectionKeys.Methods
open EnvironmentRecords (required_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {o fn : ObjectId}
  {mode : Bool} {c : Cell} {slots : DisposableSlots} {res : DisposableResource}
  {v : Value}

def push (h : Heap) (mode : Bool) (o : ObjectId) (c : Cell) (s : DisposableSlots)
    (res : DisposableResource) :=
  h.set o (c.withStack mode {s with resources := s.resources ++ [res]})

/-- A getter may transfer the list through a chain of moves before the
pending acquisition completes. No intermediate write, and no new
disposed-state check, is permitted while following the chain. -/
inductive Append (mode : Bool) (res : DisposableResource) : ObjectId → Effect Unit
  | here {h : Heap} {o : ObjectId} {c : Cell} (live : h.objects o = some c) (brand : c.stackSlots mode = some s)
      (owner : s.movedTo = none) :
      Append mode res o h (push h mode o c s res) (.ok ())
  | moved {h final : Heap} {o : ObjectId} {c : Cell} (live : h.objects o = some c) (brand : c.stackSlots mode = some s)
      (transfer : s.movedTo = some dst) (rest : Append mode res dst h final out) :
      Append mode res o h final out

private def appendStep (mode : Bool) (res : DisposableResource) (o : ObjectId) :
    Program (ObjectId ⊕ Unit) := do
  let c ← read o
  let s ← required (c.stackSlots mode)
  if let some next := s.movedTo then return .inl next
  write o (c.withStack mode {s with resources := s.resources ++ [res]})
  return .inr ()

private theorem step_iff :
    Runs δ h (appendStep mode res o) final out ↔
      ∃ c s, h.objects o = some c ∧ c.stackSlots mode = some s ∧
        match s.movedTo with
        | some dst => final = h ∧ out = .ok (.inl dst)
        | none => final = push h mode o c s res ∧ out = .ok (.inr ()) := by
  by_cases live : ∃ c, h.objects o = some c
  · obtain ⟨c,found⟩ := live
    simp only [appendStep,Bind.bind,read_at found,required_iff,found,Option.some.injEq,
      exists_eq_left',exists_and_left]
    cases slot : c.stackSlots mode with
    | none => simp
    | some s =>
      simp only [Option.some.injEq,exists_eq_left']
      cases moved : s.movedTo
      · rw [write_at found]
        simp only [push,moved]
        exact finish
      · exact finish
  · constructor
    · intro run
      cases run with
      | step read _ =>
        obtain ⟨_,seen,_⟩ := EnvironmentRecords.evidence read
        exact False.elim (live ⟨_,seen⟩)
    · exact fun ⟨c,_,seen,_⟩ => False.elim (live ⟨c,seen⟩)

theorem run_append : run δ (appendStackResource o mode res) = Append mode res o := by
  funext h final out
  apply propext
  change Runs δ h (Program.repeatFrom o (appendStep mode res)) final out ↔ _
  rw [Conventions.repeat_iff]
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun h start final out => Append mode res start h final out)
      ?_ ?_ ?_ steps
    · intro x y a u step
      obtain ⟨c,s,live,brand,rest⟩ := step_iff.mp step
      split at rest
      · cases rest.2
      · obtain ⟨rfl,eq⟩ := rest
        cases eq
        exact .here live brand (by assumption)
    · intro x y a err step
      obtain ⟨_,_,_,_,rest⟩ := step_iff.mp step
      split at rest <;> cases rest.2
    · intro x y z a b result step ih
      obtain ⟨c,s,live,brand,rest⟩ := step_iff.mp step
      split at rest
      · obtain ⟨rfl,eq⟩ := rest
        cases eq
        exact .moved live brand (by assumption) ih
      · cases rest.2
  · intro chain
    induction chain with
    | here live brand owner =>
      refine .stop (step_iff.mpr ⟨_,_,live,brand,?_⟩)
      rw [owner]
      exact ⟨rfl,rfl⟩
    | moved live brand transfer _ ih =>
      refine .more (step_iff.mpr ⟨_,_,live,brand,?_⟩) ih
      rw [transfer]
      exact ⟨rfl,rfl⟩

def callback (mode : Bool) (fn : ObjectId) : DisposableResource :=
  ⟨none,mode,some fn,by simp⟩

theorem callback_iff :
    run δ (addStackResource r mode o .undefined (some fn)) = Append mode (callback mode fn) o := by
  cases mode <;> exact run_append

def added (mode : Bool) (o : ObjectId) : Option DisposableResource → Effect Unit
  | some res => Append mode res o
  | none => success ()

/-- GetDisposeMethod, including the asynchronous fallback to a wrapped
synchronous disposer, runs before the list reference is resolved. -/
theorem run_use : run δ (useResource r mode o v) =
    followed (DeclarationAudit.acquire δ r (disposableKind r mode) v) (fun result =>
      followed (added mode o result) (fun _ => success v)) := by
  simp only [useResource,addStackResource,Bind.bind,Program.bind_assoc,run_bind,
    DeclarationAudit.run_acquire]
  congr 1
  funext result
  cases result <;> simp only [added,pure,run_append,run_done]

theorem run_defer (found : h.objects fn = some c) :
    Runs δ h (deferResource r mode o (.object fn)) final out ↔
      if c.callable then
        followed (Append mode (callback mode fn) o) (fun _ => success Value.undefined) h final out
      else final = h ∧ out = .error (.fault .typeError) := by
  simp only [deferResource,isCallable,Bind.bind,Program.bind_assoc,read_at found,pure,requireObject,done_bind]
  cases valid : c.callable
  · exact finish
  · change run δ (Program.bind (addStackResource r mode o .undefined (some fn))
      (fun _ => .done .undefined)) h final out ↔ _
    simp only [run_bind,callback_iff,ite_true,run_done]

theorem run_adopt (found : h.objects fn = some c) :
    Runs δ h (adoptResource r mode o v (.object fn)) final out ↔
      if c.callable then
        followed (run δ (createBuiltinFunction r (.disposeAdopt fn v) 0 (.str JSString.empty)))
          (fun closure => followed (Append mode (callback mode closure) o)
            (fun _ => success v)) h final out
      else final = h ∧ out = .error (.fault .typeError) := by
  simp only [adoptResource,isCallable,Bind.bind,Program.bind_assoc,read_at found,pure,requireObject,done_bind]
  cases valid : c.callable
  · exact finish
  · change run δ (Program.bind (createBuiltinFunction r (.disposeAdopt fn v) 0 (.str JSString.empty))
      (fun closure => Program.bind (addStackResource r mode o .undefined (some closure))
        (fun _ => .done v))) h final out ↔ _
    simp only [run_bind,callback_iff,ite_true,run_done]

end Ecma262.Runtime.StackConstructors

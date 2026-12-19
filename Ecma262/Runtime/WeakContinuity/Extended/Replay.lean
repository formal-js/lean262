module

public import Ecma262.Runtime.WeakContinuity.Extended.Primitive

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
Projection of an arbitrary execution to the two components relevant to
WeakRef.prototype.deref. Replacement events retain their old cell so
authorization is a local check and does not require replaying any code.
-/
namespace Ecma262.Runtime.WeakContinuity.Extended

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure State where
  objects : ObjectId → Option Cell
  kept : List Value

def view (h : Heap) : State := ⟨h.objects,h.keptAlive⟩

inductive Event where
  | replace (o : ObjectId) (old : Option Cell) (new : Cell)
  | keep (v : Value)
  | read (v : Value) (out : Outcome Value)
  | clear
  | cleanup

def Event.allowed : Event → Prop
  | .replace _ (some old) new => Edit old new
  | .clear | .cleanup => False
  | _ => True

def Authorized (log : List Event) : Prop := ∀ e ∈ log, e.allowed

/-- Check the pre-state of each object-store change and the actual
completion of each dereference. Neither is chosen by the replay. -/
def fits (δ : Dispatch) (s : State) : Event → Prop
  | .replace o old _ => s.objects o = old
  | .read v out => out = .ok (δ.derefResult v)
  | _ => True

def applyEvent (δ : Dispatch) (s : State) : Event → State
  | .replace o _ c => {s with objects := fun j => if j = o then some c else s.objects j}
  | .read v _ => {s with kept := if δ.maskedTarget v then s.kept else s.kept ++ [v]}
  | .keep v => {s with kept := s.kept ++ [v]}
  | .clear => {s with kept := []}
  | .cleanup => s

inductive Replay (δ : Dispatch) : State → List Event → State → Prop
  | nil : Replay δ s [] s
  | cons (ok : fits δ s e) (more : Replay δ (applyEvent δ s e) es f) :
      Replay δ s (e::es) f

variable {δ : Dispatch} {s m f : State} {es rest : List Event} {e : Event}

theorem Replay.append (p : Replay δ s es m) (q : Replay δ m rest f) :
    Replay δ s (es ++ rest) f := by
  induction p with
  | nil => exact q
  | cons check _ ih => exact .cons check (ih q)

theorem Replay.exact (p : Replay δ s es f) :
    es.foldl (applyEvent δ) s = f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Replay.answer (p : Replay δ s es f) (mem : Event.read v out ∈ es) :
    out = .ok (δ.derefResult v) := by
  induction p with
  | nil => cases mem
  | cons ok _ ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ok
    exact ih inside

def addition (δ : Dispatch) : Event → Option Value
  | .keep v => some v
  | .read v _ => if δ.maskedTarget v then none else some v
  | _ => none

/-- Order and multiplicity matter, including repeated reads. -/
theorem Replay.kept (p : Replay δ s es f) (never : Event.clear ∉ es) :
    f.kept = s.kept ++ es.filterMap (addition δ) := by
  induction p with
  | nil => simp
  | @cons s event es _ _ _ ih =>
    rw [ih (fun bad => never (List.mem_cons_of_mem _ bad))]
    cases event with
    | clear => exact False.elim (never (.head _))
    | read v => cases mask : δ.maskedTarget v <;> simp [addition,applyEvent,mask]
    | _ => simp [List.filterMap_cons,addition,applyEvent]

/-- Lift only the object table. No assumption on the other heap
components is needed to transport Frame. -/
private def project (s : State) : Heap := {objects := s.objects,envs := fun _ => none}

private theorem transfer {a b a' b' : Heap} (p : Frame a b)
    (left : a'.objects = a.objects) (right : b'.objects = b.objects) : Frame a' b' :=
  (Frame.keep (h := a') (f := a) (fun hit => left.symm ▸ hit)).trans
    (p.trans (.keep fun hit => right.symm ▸ hit))

private theorem safe (ok : fits δ s e) (legal : e.allowed) :
    Frame (project s) (project (applyEvent δ s e)) := by
  cases e with
  | replace o old c =>
    cases old with
    | none =>
      exact transfer (Frame.fresh (h := project s) (o := o) (c := c) ok) rfl rfl
    | some d =>
      exact transfer (Frame.edit (h := project s) (o := o) (c := d) (d := c) ok legal) rfl rfl
  | _ => exact .keep fun hit => hit

private theorem Replay.stable (p : Replay δ s es f) (auth : Authorized es) :
    Frame (project s) (project f) := by
  induction p with
  | nil => exact .keep fun x => x
  | cons ok _ ih =>
    exact (safe ok (auth _ (.head _))).trans (ih fun e mem =>
      auth _ (List.mem_cons_of_mem _ mem))

theorem Replay.frame {h final : Heap} (p : Replay δ (view h) es (view final))
    (auth : Authorized es) : Frame h final :=
  transfer (p.stable auth) rfl rfl

end Ecma262.Runtime.WeakContinuity.Extended

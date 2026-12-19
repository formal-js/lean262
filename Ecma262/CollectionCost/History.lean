module

public import Ecma262.CollectionCost.Frame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost
open Ecma262.Runtime Collections CollectionKeys.Direct
set_option maxHeartbeats 1600000

/-- Each step is a separate method execution. There is no call stack
connecting two body invocations. -/
inductive History (δ : Dispatch) (run : Op → Program Value) :
    Heap → List Op → Heap → List Value → Prop where
  | nil : History δ run h [] h []
  | cons (one : Runs δ h (run op) m (.ok response))
      (later : History δ run m ops f rest) :
      History δ run h (op::ops) f (response::rest)

def process (apply : State → Op → Value × State) (s : State) : List Op → List Value × State
  | [] => ([],s)
  | op :: ops =>
    let step := apply s op
    let after := process apply step.2 ops
    (step.1 :: after.1,after.2)

theorem exact_process {δ : Dispatch} {run : Op → Program Value}
    (heap : State → Heap) (apply : State → Op → Value × State)
    (law : ∀ s op m v, Runs δ (heap s) (run op) m (.ok v) ↔
      m = heap (apply s op).2 ∧ v = (apply s op).1)
    (s : State) (ops : List Op) (f : Heap) (values : List Value) :
    History δ run (heap s) ops f values ↔
      f = heap (process apply s ops).2 ∧ values = (process apply s ops).1 := by
  induction ops generalizing s f values with
  | nil =>
    constructor
    · intro path; cases path; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .nil
  | cons op ops ih =>
    constructor
    · intro path
      cases path with
      | cons one later =>
        obtain ⟨rfl,rfl⟩ := (law ..).mp one
        obtain ⟨rfl,rfl⟩ := (ih ..).mp later
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .cons ((law ..).mpr ⟨rfl,rfl⟩) ((ih ..).mpr ⟨rfl,rfl⟩)

namespace Counted

abbrev Request (Op : Type) := Op × List Value

def applyMap (o : ObjectId) (t : Counted Value) (op : Request MapCall) :=
  let p := t.mapOp o (argument op.2 0) (argument op.2 1) op.1
  (p.1,p.2.getD t)

def applySet (o : ObjectId) (t : Counted Unit) (op : Request SetCall) :=
  let p := t.setOp o (argument op.2 0) op.1
  (p.1,p.2.getD t)

def mapBody (r : Realm) (o : ObjectId) (op : Request MapCall) :=
  ClosureIterators.mapMethod r op.1.method (.object o) op.2

def setBody (r : Realm) (o : ObjectId) (op : Request SetCall) :=
  ClosureIterators.setMethod r op.1.method (.object o) op.2

def mapFrame (h : Heap) (o : ObjectId) (base : Cell) (t : Counted Value) :=
  frame h o {base with mapStorage := some (.load t.view)}

def setFrame (h : Heap) (o : ObjectId) (base : Cell) (t : Counted Unit) :=
  frame h o {base with setStorage := some (.load t.view)}

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h f : Heap} {c : Cell}

theorem map_step (s : Counted Value) (op : Request MapCall) (m : Heap) (v : Value) :
    Runs δ (mapFrame h o c s) (mapBody r o op) m (.ok v) ↔
      m = mapFrame h o c (applyMap o s op).2 ∧ v = (applyMap o s op).1 := by
  unfold mapFrame mapBody applyMap
  have step := map_run (δ := δ) (r := r) (s := s) (f := m) (out := .ok v)
    (frame_get h o {c with mapStorage := some (.load s.view)}) rfl op.1 op.2
  dsimp only at step
  rw [step]
  cases s.mapOp o (argument op.2 0) (argument op.2 1) op.1 with
  | mk response change =>
    cases change with
    | none => simp [expose,install]
    | some after =>
      simp only [expose,Option.map,install,Option.getD,Except.ok.injEq]
      rw [frame_set h o (c := {c with mapStorage := some (.load s.view)})
        (d := {c with mapStorage := some (.load after.view)}) rfl rfl]

theorem set_step (s : Counted Unit) (op : Request SetCall) (m : Heap) (v : Value) :
    Runs δ (setFrame h o c s) (setBody r o op) m (.ok v) ↔
      m = setFrame h o c (applySet o s op).2 ∧ v = (applySet o s op).1 := by
  unfold setFrame setBody applySet
  have step := set_run (δ := δ) (r := r) (s := s) (f := m) (out := .ok v)
    (frame_get h o {c with setStorage := some (.load s.view)}) rfl op.1 op.2
  dsimp only at step
  rw [step]
  cases s.setOp o (argument op.2 0) op.1 with
  | mk response change =>
    cases change with
    | none => simp [expose,install]
    | some after =>
      simp only [expose,Option.map,install,Option.getD,Except.ok.injEq]
      rw [frame_set h o (c := {c with setStorage := some (.load s.view)})
        (d := {c with setStorage := some (.load after.view)}) rfl rfl]

private theorem reload {x : Option (Storage α)} (eq : x.map Storage.view = some xs) :
    some (Storage.load xs) = x := by
  obtain ⟨s,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [Storage.load_view]

theorem map_history {s : Counted Value} (found : h.objects o = some c) (slot : c.mapData = some s.view)
    (ops : List (Request MapCall)) (answers : List Value) :
    History δ (mapBody r o) h ops f answers ↔
      f = mapFrame h o c (process (applyMap o) s ops).2 ∧
      answers = (process (applyMap o) s ops).1 := by
  have init : mapFrame h o c s = h :=
    frame_same (by rw [found]; congr 1; rw [reload slot])
  have steps := exact_process (δ := δ) (run := mapBody r o) (mapFrame h o c)
    (applyMap o) map_step s ops f answers
  rw [init] at steps
  exact steps

theorem set_history {t : Counted Unit} (found : h.objects o = some c) (slot : c.setData = some t.view)
    (ops : List (Request SetCall)) (answers : List Value) :
    History δ (setBody r o) h ops f answers ↔
      f = setFrame h o c (process (applySet o) t ops).2 ∧
      answers = (process (applySet o) t ops).1 := by
  have init : setFrame h o c t = h :=
    frame_same (by rw [found]; congr 1; rw [reload slot])
  have steps := exact_process (δ := δ) (run := setBody r o) (setFrame h o c)
    (applySet o) set_step t ops f answers
  rw [init] at steps
  exact steps

end Counted
end Ecma262.CollectionCost

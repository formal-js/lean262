module

public import Ecma262.Runtime.ArrayInstances.Execution
public import Ecma262.Runtime.InvariantAudit.AccessorEffects
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.BufferConstructors.Creation

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

/-- A path in the pre-call store to the first accessor. Ordinary
intermediate prototypes may be outside the tracked region. -/
inductive Path (h : Heap) (k : Key) (g s : Accessor) : ObjectId → Prop
  | here {o : ObjectId} {c : Cell} {e z : Bool}
      (found : h.objects o = some c) (plain : Plain c)
      (own : c.base.own k = some ⟨.accessor g s,e,z⟩) : Path h k g s o
  | parent {o p : ObjectId} {c : Cell}
      (found : h.objects o = some c) (plain : Plain c) (miss : c.base.own k = none)
      (link : c.base.prototype = some p) (next : Path h k g s p) : Path h k g s o

theorem Path.hit (path : Path h k g s o) (found : h.objects o = some c)
    (own : c.base.own k = some p) : p.fields = .accessor g s := by
  cases path with
  | here f _ present =>
    cases Option.some.inj (found.symm.trans f)
    cases Option.some.inj (own.symm.trans present)
    rfl
  | parent f _ miss =>
    cases Option.some.inj (found.symm.trans f)
    rw [miss] at own
    contradiction

theorem run_body {m : Method α} {prog : Program α} {out : Outcome α}
    (dispatch : Implements δ) (live : h.objects o = some c) (plain : Plain c)
    (body : ordinaryBody o c m = some prog) :
    Runs δ h (invoke o m) f out ↔ Runs δ h prog f out := by
  have selected := (dispatch h.contexts _ _ plain _).trans body
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      cases tail
      cases cmd with
      | invoke cell method execution =>
        cases Option.some.inj (live.symm.trans cell)
        cases Option.some.inj (selected.symm.trans method)
        exact execution
  · exact fun run => .step (.invoke live selected run) .done

theorem pureStep {m : Method α} {x : α} {out : Outcome β} {cont : α → Program β}
    (dispatch : Implements δ) (live : h.objects o = some c) (plain : Plain c)
    (body : ordinaryBody o c m = some (.done x)) :
    Runs δ h (Program.bind (invoke o m) cont) f out ↔ Runs δ h (cont x) f out := by
  rw [Conventions.question_iff]
  simp only [run_body dispatch live plain body]
  constructor
  · rintro (⟨_,_,done,run⟩|⟨_,bad,_⟩)
    · cases done; exact run
    · cases bad
  · exact fun run => .inl ⟨_,_,.done,run⟩

def readAction (g : Accessor) (recv : Value) : Program Value :=
  match g with
  | none => .done .undefined
  | some getter => call (.object getter) recv

def writeAction (s : Accessor) (recv v : Value) : Program Bool :=
  match s with
  | none => .done false
  | some setter => do
    let _ ← call (.object setter) recv [v]
    return true

/-- Prototype traversal neither changes the receiver nor performs a
post-callback read, even if the getter deletes the property itself. -/
theorem get {out : Outcome Value} (dispatch : Implements δ) (path : Path h k g s o) :
    Runs δ h (invoke o (.get k recv)) f out ↔ Runs δ h (readAction g recv) f out := by
  induction path with
  | @here o c _ _ live plain own =>
    rw [run_body (prog := ordinaryGet o k recv) dispatch live plain rfl]
    simp only [ordinaryGet,Bind.bind,pureStep (m := .own k) (x := c.base.own k) dispatch live plain rfl,own]
    cases g <;> rfl
  | @parent o p c live plain miss link _ ih =>
    rw [run_body (prog := ordinaryGet o k recv) dispatch live plain rfl]
    simp only [ordinaryGet,Bind.bind,pureStep (m := .own k) (x := c.base.own k) dispatch live plain rfl,
      miss,pureStep (m := .getProto) (x := c.base.prototype) dispatch live plain rfl,link]
    exact ih

theorem set {out : Outcome Bool} (dispatch : Implements δ) (path : Path h k g s o) :
    Runs δ h (invoke o (.set k v recv)) f out ↔ Runs δ h (writeAction s recv v) f out := by
  induction path with
  | @here o c _ _ live plain own =>
    rw [run_body (prog := ordinarySet o k v recv) dispatch live plain rfl]
    simp only [ordinarySet,Bind.bind,pureStep (m := .own k) (x := c.base.own k) dispatch live plain rfl,own]
    cases s <;> rfl
  | @parent o p c live plain miss link _ ih =>
    rw [run_body (prog := ordinarySet o k v recv) dispatch live plain rfl]
    simp only [ordinarySet,Bind.bind,pureStep (m := .own k) (x := c.base.own k) dispatch live plain rfl,
      miss,ordinarySetWithOwnDescriptor,Option.isNone_none,ite_true,
      pureStep (m := .getProto) (x := c.base.prototype) dispatch live plain rfl,link]
    exact ih


/-- Restriction on the callback in this invocation, not its returned
value. Throws and faults are permitted, escaping function-body returns
are not. A callback may rewrite any object's base via ordinary edits. -/
def Callback (δ : Dispatch) (h : Heap) (fn : Accessor) (recv : Value) (args : List Value) :=
  callable h fn ∧ ∀ i, fn = some i → ∀ f out, Runs δ h (call (.object i) recv args) f out →
    Effects h f ∧ ∀ x, out ≠ .error (.returned x)

def Covered (δ : Dispatch) (h : Heap) (o : ObjectId) : Method α → Prop
  | .get k recv => ∃ g s, Path h k g s o ∧ Callback δ h g recv []
  | .set k v recv => ∃ g s, Path h k g s o ∧ Callback δ h s recv [v]
  | .getProto | .extensible | .prevent | .own _ | .defineOwn .. | .ownKeys | .delete _ => True
  | _ => False

/-- For accessor calls with present functions the old Answer predicate
is too strong. Normal getter results are unrestricted, and a setter's
normal result is discarded in favour of true. -/
inductive Answered (h f : Heap) (o : ObjectId) (c : Cell) : Method α → α → Prop
  | plain {m : Method α} {x : α} (ok : Answer h f o c m x) : Answered h f o c m x
  | getter {k : Key} {recv x : Value} {i : ObjectId} {s : Accessor}
      (path : Path h k (some i) s o) : Answered h f o c (.get k recv) x
  | setter {k : Key} {recv x : Value} {i : ObjectId} {g : Accessor}
      (path : Path h k g (some i) o) : Answered h f o c (.set k x recv) true

def Raw (h f : Heap) (o : ObjectId) (c : Cell) (m : Method α) (out : Outcome α) :=
  Effects h f ∧ match out with
  | .ok x => Answered h f o c m x
  | .error (.returned _) => False
  | .error _ => True

theorem read {out : Outcome Value} (dispatch : Implements δ) (live : h.objects o = some c)
    (path : Path h k g s o) (ok : Callback δ h g recv [])
    (ran : Runs δ h (invoke o (.get k recv)) f out) : Raw h f o c (.get k recv) out := by
  have run := (get dispatch path).mp ran
  cases g with
  | none =>
    cases run
    refine ⟨.refl _,Answered.plain ?_⟩
    intro p own
    rw [path.hit live own]
  | some i =>
    obtain ⟨move,valid⟩ := ok.2 _ rfl _ _ run
    refine ⟨move,?_⟩
    cases out with
    | ok => exact .getter path
    | error err => cases err <;> first | trivial | exact valid _ rfl

theorem write {out : Outcome Bool} (dispatch : Implements δ) (live : h.objects o = some c)
    (path : Path h k g s o) (ok : Callback δ h s recv [v])
    (ran : Runs δ h (invoke o (.set k v recv)) f out) : Raw h f o c (.set k v recv) out := by
  have run := (set dispatch path).mp ran
  cases s with
  | none =>
    cases run
    refine ⟨.refl _,Answered.plain ?_⟩
    intro p own
    rw [path.hit live own]
  | some i =>
    rcases Conventions.question_iff.mp run with ⟨_,_,called,done⟩|⟨err,called,rfl⟩
    · cases done
      exact ⟨(ok.2 _ rfl _ _ called).1,Answered.setter path⟩
    obtain ⟨move,valid⟩ := ok.2 _ rfl _ _ called
    refine ⟨move,?_⟩
    cases err <;> first | trivial | exact valid _ rfl


theorem save {out : Outcome Bool} {change : Bool × Ordinary}
    (live : h.objects o = some c) (edit : Edit h c.base change.2)
    (run : Runs δ h (saveChange o c change) f out) :
    Effects h f ∧ out = .ok change.1 ∧
      (change.1 = true → f.objects o = some {c with base := change.2}) := by
  obtain ⟨ok,a⟩ := change
  cases ok
  · cases run; exact ⟨.refl _,rfl,fun h => (Bool.false_ne_true h).elim⟩
  · obtain ⟨rfl,rfl⟩ := (ArrayInstances.write_iff live a true).mp run
    exact ⟨.edit live edit,rfl,fun _ => by simp [Heap.set]⟩

theorem raw {m : Method α} {out : Outcome α} (dispatch : Implements δ)
    (live : h.objects o = some c) (plain : Plain c)
    (scope : Covered δ h o m) (typed : wellTyped h m) (run : Runs δ h (invoke o m) f out) :
    Raw h f o c m out := by
  cases m <;> try exact False.elim scope
  case get =>
    obtain ⟨_,_,path,ok⟩ := scope
    exact read dispatch live path ok run
  case set =>
    obtain ⟨_,_,path,ok⟩ := scope
    exact write dispatch live path ok run
  case prevent =>
    rw [run_body (prog := saveChange o c (true,c.base.preventExtensions)) dispatch live plain rfl] at run
    obtain ⟨move,rfl,found⟩ := save live (change := (true,c.base.preventExtensions)) .prevent run
    exact ⟨move,Answered.plain ⟨rfl,_,found rfl,rfl⟩⟩
  case defineOwn k d =>
    rw [run_body (prog := saveChange o c (c.base.defineOwnProperty k d)) dispatch live plain rfl] at run
    obtain ⟨move,rfl,_⟩ := save live (change := c.base.defineOwnProperty k d) (.define k d typed) run
    exact ⟨move,Answered.plain rfl⟩
  case delete k =>
    rw [run_body (prog := saveChange o c (c.base.delete k)) dispatch live plain rfl] at run
    obtain ⟨move,rfl,_⟩ := save live (change := c.base.delete k) (.delete k) run
    exact ⟨move,Answered.plain rfl⟩
  all_goals
    first
    | rw [run_body (prog := .done c.base.prototype) dispatch live plain rfl] at run
    | rw [run_body (prog := .done c.base.extensible) dispatch live plain rfl] at run
    | rw [run_body (prog := .done c.base.ownPropertyKeys) dispatch live plain rfl] at run
    | rename_i j; rw [run_body (prog := .done (c.base.own j)) dispatch live plain rfl] at run
    cases run
    exact ⟨.refl _,Answered.plain ⟨rfl,rfl⟩⟩

theorem expose {m : Method α} {out : Outcome α} (dispatch : Implements δ)
    (live : h.objects o = some c) (plain : Plain c)
    (scope : Covered δ h o m) (typed : wellTyped h m)
    (run : Runs δ h (exposeThrow r (invoke o m)) f out) :
    Effects h f ∧ ((∃ x, out = .ok x ∧ Answered h f o c m x) ∨ ∃ v, out = .error (.thrown v)) := by
  cases out with
  | ok x =>
    obtain ⟨move,ans⟩ := raw dispatch live plain scope typed
      (BufferConstructors.exposed_ok.mp run)
    exact ⟨move,.inl ⟨x,rfl,ans⟩⟩
  | error err =>
    obtain ⟨u,rawErr,ran,pub⟩ := CollectionAbrupt.expose_error.mp run
    obtain ⟨move,ans⟩ := raw dispatch live plain scope typed ran
    cases rawErr with
    | returned => exact False.elim ans
    | thrown y =>
      obtain ⟨rfl,rfl⟩ := pub
      exact ⟨move,.inr ⟨y,rfl⟩⟩
    | fault e =>
      obtain ⟨id,fresh,rfl,rfl⟩ := pub
      exact ⟨move.trans (.alloc fresh _),.inr ⟨_,rfl⟩⟩


end Ecma262.Runtime.InvariantAudit.Accessors

module

public import Ecma262.Runtime.Tail.Resources.LexicalBody

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open CallableAudit (Concise code afterSetup finish)
open InvariantAudit.Callable (context)
open Effects (released)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to it : ObjectId} {id : EnvId} {a : Arrow opts} {result : Outcome (ObjectId ⊕ Value)}

/-- The scope and object fields constrain the initial store, not an
execution. In particular the next identity must be read through the
closure's own lexical this environment. -/
structure Bound (table : Table opts) (h : Heap) (fn : ObjectId) (a : Arrow opts)
    (to : ObjectId) : Prop where
  selected : table fn = some a
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function a.slots ∧
    c.realm = some a.home ∧ c.callable = true
  outer : ∃ e, h.envs a.slots.scope = some (.function e) ∧
    e.thisBinding = .initialized (.object to)

/-- The terminal body returns its lexical this. All the preceding
arrows call theirs in tail position. No fresh addresses are prescribed. -/
inductive Path (table : Table opts) (h : Heap) : ObjectId → Nat → ObjectId → Prop
  | last {fn to : ObjectId} {a : Arrow opts} (bound : Bound table h fn a to) (stop : a.tail = false) : Path table h fn 0 to
  | call {fn to : ObjectId} {a : Arrow opts} (bound : Bound table h fn a to) (tail : a.tail = true)
      (more : Path table h to n value) : Path table h fn (n+1) value

def Arrow.ready (a : Arrow opts) (h : Heap) (fn : ObjectId) (id : EnvId) (it : ObjectId) :=
  afterSetup h a.home fn a.slots [] id it

def Fresh (h : Heap) (id : EnvId) (it : ObjectId) :=
  h.envs id = none ∧ h.objects it = none ∧ h.generators it = none

def Extends (h f : Heap) :=
  (∀ i c, h.objects i = some c → f.objects i = some c) ∧
  (∀ i e, h.envs i = some e → f.envs i = some e)

theorem Fresh.grows (free : Fresh h id it) (a : Arrow opts) (fn : ObjectId)
    (stack : ContextStack) :
    Extends h {a.ready h fn id it with contexts := stack} := by
  constructor
  · exact CallableAudit.setup_fresh (args := []) free.2.1
  · intro j e present
    have diff : j ≠ id := by rintro rfl; rw [free.1] at present; contradiction
    exact (EnvironmentRecords.elsewhere diff).trans present

theorem Bound.grows (b : Bound table h fn a to) (ext : Extends h f) :
    Bound table f fn a to := by
  obtain ⟨c,live,more⟩ := b.live
  obtain ⟨e,found,eq⟩ := b.outer
  exact ⟨b.selected,⟨c,ext.1 _ _ live,more⟩,e,ext.2 _ _ found,eq⟩

theorem Path.grows (p : Path table h fn n to) (ext : Extends h f) :
    Path table f fn n to := by
  induction p with
  | last b stop => exact .last (b.grows ext) stop
  | call b tail _ ih => exact .call (b.grows ext) tail ih

theorem Path.live (p : Path table h fn n to) :
    ∃ c, h.objects fn = some c ∧ c.callable = true := by
  cases p with
  | last b _ | call b _ _ =>
    obtain ⟨c,live,_,_,yes⟩ := b.live
    exact ⟨c,live,yes⟩

theorem Bound.lookup (b : Bound table h fn a to) (free : Fresh h id it) :
    Exact δ (a.ready h fn id it) resolveThisBinding (a.ready h fn id it) (.object to) := by
  obtain ⟨outer,found,value⟩ := b.outer
  exact CallableAudit.lexical_this a.shape free.1 found value

/-- One specialization of PrepareForOrdinaryCall and EvaluateBody. No
arguments object or BindThisValue action is needed for lexical arrows.
The function environment, iterator object and generator are allocated by
the same runtime commands as the ordinary execution. -/
def Arrow.enter (a : Arrow opts) (fn : ObjectId) : Program (ObjectId ⊕ Value) := do
  let ctx ← prepareForOrdinaryCall a.home fn a.slots none
  Effects.push .bounded ctx
  ordinaryCallBindThis ctx a.slots.thisMode .undefined
  functionDeclarationInstantiation a.home fn a.slots (code (statement a.home a.tail)) []
  exit a.tail

def step (table : Table opts) (fn : ObjectId) : Program (ObjectId ⊕ Value) := do
  let a ← required (table fn)
  a.enter fn

def short (h : Heap) := {h with contexts := inheritedFrame h.contexts}

theorem setup (sel : table fn = some a) :
    Runs δ h (step table fn) f result ↔
      ∃ id it, Fresh h id it ∧ Runs δ (a.ready (short h) fn id it) (exit a.tail) f result := by
  have skip (ctx : ExecutionContext) :
      ordinaryCallBindThis ctx a.slots.thisMode .undefined = .done () := by
    rw [a.shape.lexical];rfl
  simp only [step,Bind.bind,sel,EnvironmentRecords.required_iff,Option.some.injEq,
    exists_eq_left']
  unfold Arrow.enter
  simp only [prepareForOrdinaryCall,Bind.bind,Program.bind_assoc,skip]
  rw [Conventions.steps_iff]
  have stage (id : EnvId) :
      Runs δ (EnvironmentRecords.store h id (.function
        (.create fn (a.slots.thisMode == .lexical) a.slots.scope none)))
        (Program.bind (Effects.push .bounded (context a.home fn a.slots id)) (fun _ =>
         Program.bind (functionDeclarationInstantiation a.home fn a.slots
           (code (statement a.home a.tail)) []) (fun _ => exit a.tail))) f result ↔
        ∃ it, h.objects it = none ∧ h.generators it = none ∧
          Runs δ (a.ready (short h) fn id it) (exit a.tail) f result := by
    rw [Conventions.steps_iff]
    constructor
    · rintro ⟨_,_,push,body⟩
      obtain ⟨rfl,rfl⟩ := (Effects.push_iff _ _).mp push
      rcases Conventions.steps_iff.mp body with ⟨_,_,init,tail⟩
      obtain ⟨it,free,unused,rfl,rfl⟩ :=
        (CallableAudit.instantiate (h := short h) (home := a.home) (fn := fn) (args := [])
          (body := statement a.home a.tail) (id := id) a.shape).mp init
      exact ⟨it,free,unused,tail⟩
    · rintro ⟨it,free,unused,tail⟩
      refine ⟨_,.ok (), (Effects.push_iff _ _).mpr ⟨rfl,rfl⟩,?_⟩
      exact Conventions.steps_iff.mpr ⟨_,.ok (),
        (CallableAudit.instantiate (h := short h) (home := a.home) (fn := fn) (args := [])
          (body := statement a.home a.tail) (id := id) a.shape).mpr ⟨it,free,unused,rfl,rfl⟩,tail⟩
  constructor
  · rintro ⟨_,_,newId,rest⟩
    obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.fresh_iff.mp newId
    obtain ⟨it,free,unused,tail⟩ := (stage id).mp rest
    exact ⟨id,it,⟨fresh,free,unused⟩,tail⟩
  · rintro ⟨id,it,⟨fresh,free,unused⟩,tail⟩
    exact ⟨_,.ok id,EnvironmentRecords.fresh_iff.mpr ⟨id,fresh,rfl,rfl⟩,
      (stage id).mpr ⟨it,free,unused,tail⟩⟩

end Ecma262.Runtime.Tail.Resources.Lexical

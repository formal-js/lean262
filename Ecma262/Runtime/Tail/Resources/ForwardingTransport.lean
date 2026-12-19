module

public import Ecma262.Runtime.Tail.Resources.Forwarding
public import Ecma262.Runtime.PromiseAudit.Dispatch

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter wrap)
open Effects (Target)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
  {δ : Dispatch} {h f : Heap} {a : Site} {x : Target} {more : List Site}
  {r : Realm} {op : Builtin} {out : Outcome Value} {p : Program α}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Stack independence at one dispatch and heap. Programs need not have
this property for arbitrary dispatches (which could inspect raw stacks). -/
def Transport (δ : Dispatch) (h : Heap) (p : Program α) :=
  ∀ ⦃xs ys : ContextStack⦄ ⦃f : Heap⦄ ⦃out : Outcome α⦄, Agreement xs ys →
    Runs δ (stacked h xs) p f out → f.contexts = xs ∧ Runs δ (stacked h ys) p (stacked f ys) out

theorem transport (ok : Stable p) : Transport δ h p := by
  intro xs ys f out agree ran
  exact ok (h := stacked h xs) agree ran

theorem Transport.expose (ok : Transport δ h p) (r : Realm) : Transport δ h (exposeThrow r p) := by
  intro xs ys f out agree work
  cases out with
  | ok =>
    obtain ⟨eq,ran⟩ := ok agree (BufferConstructors.exposed_ok.mp work)
    exact ⟨eq,ran.expose_normal r⟩
  | error e =>
    obtain ⟨m,raw,start,last⟩ := CollectionAbrupt.expose_error.mp work
    obtain ⟨eq,ran⟩ := ok agree start
    cases raw with
    | fault which =>
      obtain ⟨id,free,rfl,rfl⟩ := last
      exact ⟨eq,CollectionAbrupt.expose_error.mpr ⟨_,_,ran,id,free,rfl,rfl⟩⟩
    | _ =>
      obtain ⟨rfl,rfl⟩ := last
      exact ⟨eq,CollectionAbrupt.expose_error.mpr ⟨_,_,ran,rfl,rfl⟩⟩

theorem Transport.push (ok : Transport δ h p) (ctx : ExecutionContext) :
    Transport δ h (withContext ctx p) := by
  intro xs ys f out agree work
  obtain ⟨mid,body,rfl⟩ := GlobalAudit.restored.mp work
  have moved := (ok (agree.push ctx) body).2
  exact ⟨rfl,GlobalAudit.restored.mpr ⟨_,moved,rfl⟩⟩

theorem invoke (code : PromiseAudit.Code r h x.fn op) :
    Runs machine h x.invoke f out ↔
      Runs machine h (wrap r x.fn (builtinCall r x.fn op x.recv x.args opts)) f out := by
  obtain ⟨c,live,tag,own,_⟩ := code.live
  apply StringInstances.invoke_iff live
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,own,Option.map_some,wrap,active]

theorem builtin (code : PromiseAudit.Code r h x.fn op)
    (body : Transport machine h (builtinCall r x.fn op x.recv x.args opts)) :
    Transport machine h x.invoke := by
  intro xs ys f out agree work
  have atStack (zs) : PromiseAudit.Code r (stacked h zs) x.fn op := ⟨code.live⟩
  rw [invoke (atStack xs)] at work
  rw [invoke (atStack ys)]
  exact ((body.expose r).push (active r x.fn)) agree work

theorem Transport.saved_iff {xs ys : ContextStack} {p : Program Value}
    (ok : Transport δ h p) (eq : Agreement xs ys) :
    saved δ h.contexts (stacked h xs) p f out ↔ saved δ h.contexts (stacked h ys) p f out := by
  constructor
  · rintro ⟨m,go,rfl⟩
    exact ⟨_,(ok eq go).2,rfl⟩
  · rintro ⟨m,go,rfl⟩
    exact ⟨_,(ok eq.symm go).2,rfl⟩

/-- All finite outcomes in both directions, at the actual dispatcher. -/
theorem equivalent (ready : Ready h more x) (ok : Transport machine h x.invoke) :
    Runs machine h (around x more).invoke f out ↔
    Runs machine h (run .bounded (around x more)) f out := by
  cases more with
  | nil =>
    obtain ⟨c,found,_,stop⟩ := ready.final
    simp only [around,run,Bind.bind,CollectionKeys.Methods.read_at found,stop]
  | cons a more =>
    rw [dispatch ready,loop ready]
    exact (ok.expose _).saved_iff (frames_agree _ _ _).2.2

theorem builtin_equivalent (ready : Ready h more x) (code : PromiseAudit.Code r h x.fn op)
    (ok : Stable (builtinCall r x.fn op x.recv x.args opts)) :
    Runs machine h (around x more).invoke f out ↔
    Runs machine h (run .bounded (around x more)) f out :=
  equivalent ready (builtin code (transport ok))

end Ecma262.Runtime.Tail.Resources.Forwarding

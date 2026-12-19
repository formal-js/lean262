module

public import Ecma262.Runtime.JSONEvaluation
public import Ecma262.Runtime.DestructuringAudit.Fresh.Definition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONModuleQueue
open JSON JSON.LiteralEvaluation
open DestructuringAudit

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1600000

/-- Only the two built-in kinds of property definition used by JSON
literals are needed. Host objects, functions and proxies are unrestricted. -/
structure Definitions (δ : Dispatch) : Prop where
  arrays : TemplateAudit.Arrays δ
  objects : ∀ (stack : ContextStack) (o : ObjectId) (a : Ordinary) (name : JSString) (v : Value),
    δ.body stack o {base := a} (.defineOwn (.str name) (dataDescriptor v)) =
      some (saveChange o {base := a} (a.defineOwnProperty (.str name) (dataDescriptor v)))

theorem standard (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) : Definitions (ecmaDispatch caller opts host policy) :=
  ⟨TemplateAudit.ecma caller opts host policy,fun _ _ _ _ _ => rfl⟩

/-- During a sequence of property definitions, the enclosing literal's
own cell may be updated. Nested literal evaluations must preserve it.
Allocation can always choose an arbitrary currently unused identity. -/
structure Frame (guard : ObjectId → Prop) (h f : Heap) : Prop where
  cells : ∀ o c, guard o → h.objects o = some c → f.objects o = some c
  modules : f.modules = h.modules
  graph : f.loadRequests = h.loadRequests
  dynamic : f.dynamicRequests = h.dynamicRequests
  states : f.loadingStates = h.loadingStates
  history : f.importHistory = h.importHistory
  jobs : f.promiseJobs = h.promiseJobs
  contexts : f.contexts = h.contexts

abbrev Extends := Frame (fun _ => True)
abbrev Updating (o : ObjectId) := Frame (fun id => id ≠ o)

variable {δ : Dispatch} {h mid f : Heap} {o : ObjectId} {c : Cell}
  {r : Realm} {guard : ObjectId → Prop} {a : Ordinary} {n i : Nat}

theorem Frame.same : Frame guard h h :=
  ⟨fun _ _ _ p => p,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Frame.trans (first : Frame guard h mid) (next : Frame guard mid f) : Frame guard h f :=
  ⟨fun x cell ok seen => next.cells _ _ ok (first.cells x cell ok seen),
    next.modules.trans first.modules,next.graph.trans first.graph,next.dynamic.trans first.dynamic,
    next.states.trans first.states,next.history.trans first.history,next.jobs.trans first.jobs,
    next.contexts.trans first.contexts⟩

theorem Frame.child (child : Extends h mid) (tail : Updating o (mid.set o c) f) :
    Updating o h f :=
  Frame.trans ⟨fun x b ne found => (Heap.get_other mid o x c ne).trans (child.cells x b trivial found),
    child.modules,child.graph,child.dynamic,child.states,child.history,child.jobs,child.contexts⟩ tail

theorem Frame.fresh (unused : h.objects o = none) (tail : Updating o (h.set o c) f) :
    Extends h f := by
  refine ⟨?_,tail.modules,tail.graph,tail.dynamic,tail.states,tail.history,tail.jobs,tail.contexts⟩
  intro x b _ found
  have ne : x ≠ o := by rintro rfl; rw [unused] at found; contradiction
  exact tail.cells x b ne ((Heap.get_other h o x c ne).trans found)

/-- Substitute arbitrary request queues and issue histories. The
identity choices, all other heap effects and the outcome stay fixed. -/
def redirect (h donor : Heap) : Heap :=
  {h with
    loadRequests := donor.loadRequests, dynamicRequests := donor.dynamicRequests,
    issuedGraph := donor.issuedGraph, issuedDynamic := donor.issuedDynamic}

def Replay (δ : Dispatch) (h : Heap) (p : Program α) (f : Heap) (out : Outcome α) :=
  ∀ donor, Runs δ (redirect h donor) p (redirect f donor) out

/-- A finite execution returns normally and all changes to the object
store concern allocations made during the execution itself. -/
def Quiet (δ : Dispatch) (p : Program Value) : Prop :=
  ∀ {h f out}, Runs δ h p f out → Extends h f ∧ (∃ v, out = .ok v) ∧ Replay δ h p f out

private theorem object_write (defs : Definitions δ) (live : h.objects o = some {base := a})
    (ready : Ready a) (name : JSString) (v : Value) :
    TemplateAudit.Exact δ h (createDataPropertyOrThrow o (.str name) v)
      (h.set o {base := putField a (name,v)}) () := by
  apply TemplateAudit.Exact.define
  intro last out
  rw [Conventions.method_iff]
  have route := defs.objects h.contexts o a name v
  rw [define_ok a name v ready] at route
  constructor
  · rintro ⟨_,_,seen,body,run⟩
    cases seen.symm.trans live
    cases body.symm.trans route
    exact (ArrayInstances.save_iff live _).mp run
  · intro result
    exact ⟨_,_,live,route,(ArrayInstances.save_iff live _).mpr result⟩

private theorem properties (defs : Definitions δ) (ps : List (JSString × Program Value))
    (children : ∀ field ∈ ps, Quiet δ field.2) (live : h.objects o = some {base := a})
    (ready : Ready a) (run : Runs δ h (objectTail o ps) f out) :
    Updating o h f ∧ out = .ok (.object o) ∧ Replay δ h (objectTail o ps) f out := by
  induction ps generalizing h a with
  | nil => cases run; exact ⟨.same,rfl,fun _ => .done⟩
  | cons pair ps ih =>
    obtain ⟨name,p⟩ := pair
    rw [object_cons] at run
    rw [List.forall_mem_cons] at children
    obtain ⟨mid,_,rhs,next⟩ := Conventions.steps_iff.mp run
    obtain ⟨child,⟨v,rfl⟩,again⟩ := children.1 rhs
    have found := child.cells o _ trivial live
    obtain ⟨_,_,write,tail⟩ := Conventions.steps_iff.mp next
    obtain ⟨rfl,rfl⟩ := (object_write defs found ready name v _ _).mp write
    obtain ⟨later,eq,rest⟩ := ih children.2 (Heap.get_set ..) (ready_put a (name,v) ready) tail
    refine ⟨Frame.child child later,eq,fun donor => ?_⟩
    rw [object_cons]
    exact Runs.bind_normal (again donor) (Runs.bind_normal
      ((object_write defs (h := redirect mid donor) found ready name v _ _).mpr ⟨rfl,rfl⟩)
      (rest donor))

private theorem elements (defs : Definitions δ) (items : List (Program Value))
    (children : ∀ p ∈ items, Quiet δ p) (live : h.objects o = some c)
    (ready : Fresh.Ready c n) (run : Runs δ h (arrayTail o i items) f out) :
    Updating o h f ∧ out = .ok (.object o) ∧ Replay δ h (arrayTail o i items) f out := by
  induction items generalizing h c n i with
  | nil => cases run; exact ⟨.same,rfl,fun _ => .done⟩
  | cons p ps ih =>
    rw [array_cons] at run
    rw [List.forall_mem_cons] at children
    obtain ⟨mid,_,rhs,next⟩ := Conventions.steps_iff.mp run
    obtain ⟨child,⟨v,rfl⟩,again⟩ := children.1 rhs
    have found := child.cells o c trivial live
    obtain ⟨post,_,key,more⟩ := Conventions.steps_iff.mp next
    obtain ⟨same,s,format,rfl⟩ := (Fresh.index_run i δ _ _).mp key
    subst post
    obtain ⟨_,_,write,tail⟩ := Conventions.steps_iff.mp more
    obtain ⟨rfl,rfl⟩ := (ready.definition defs.arrays found format v _ _).mp write
    obtain ⟨later,eq,rest⟩ := ih children.2 (Heap.get_set ..) (ready.install format v).ready tail
    refine ⟨Frame.child child later,eq,fun donor => ?_⟩
    rw [array_cons]
    exact Runs.bind_normal (again donor) (Runs.bind_normal
      ((Fresh.index_run i δ _ _).mpr ⟨rfl,s,format,rfl⟩) (Runs.bind_normal
      ((ready.definition defs.arrays (h := redirect mid donor) found format v _ _).mpr ⟨rfl,rfl⟩)
      (rest donor)))

theorem object (defs : Definitions δ) (ps : List (JSString × Program Value))
    (children : ∀ field ∈ ps, Quiet δ field.2) : Quiet δ (evalObject r ps) := by
  intro h f out run
  change Runs δ h (Program.bind (alloc {base := Ordinary.create (some r.objectProto)})
    (fun o => objectTail o ps)) f out at run
  obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp run
  obtain ⟨o,fresh,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
  obtain ⟨frame,eq,again⟩ := properties defs ps children (Heap.get_set ..) (ready_create _) tail
  exact ⟨Frame.fresh fresh frame,⟨_,eq⟩,fun donor =>
    Runs.bind_normal (ArrayInstances.alloc_iff.mpr ⟨o,fresh,rfl,rfl⟩) (again donor)⟩

theorem array (defs : Definitions δ) (items : List (Program Value))
    (children : ∀ p ∈ items, Quiet δ p) : Quiet δ (evalArray r items) := by
  intro h f out run
  change Runs δ h (Program.bind (alloc (ArrayInstances.initial r 0))
    (fun o => arrayTail o 0 items)) f out at run
  obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp run
  obtain ⟨o,fresh,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
  obtain ⟨frame,eq,again⟩ := elements defs items children (Heap.get_set ..) (Fresh.ready_new r) tail
  exact ⟨Frame.fresh fresh frame,⟨_,eq⟩,fun donor =>
    Runs.bind_normal (ArrayInstances.alloc_iff.mpr ⟨o,fresh,rfl,rfl⟩) (again donor)⟩

end Ecma262.Runtime.JSONModuleQueue

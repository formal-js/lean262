module

import Std.Data.TreeMap.Lemmas
public import Ecma262.Runtime.Runner.Frame
public import Ecma262.Runtime.Runner.Base
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner
namespace Segment

/-- During suspension the caller stack has to be preserved literally.
Realm fields include functions, so comparing context identifiers would
not suffice. Track the tail along each segment. The head can change as blocks
open and close. Save its actual value at the suspension point. -/
def localStep : {α : Type} → Command α → Bool
  | _, .replaceContexts _ | _, .invoke .. | _, .directEval .. | _, .ensureCompile _
  | _, .hostEnsure _ | _, .debugAction | _, .makeJobCallback _ | _, .enterJobCallback ..
  | _, .leaveJobCallback .. | _, .resumeAsync .. | _, .hostLoadImportedModule ..
  | _, .getImportMetaProperties _ | _, .finalizeImportMeta .. | _, .syntheticSteps ..
  | _, .driveGenerator .. | _, .resumeWait ..
  | _, .resizeBuffer .. | _, .growBuffer .. => false
  | _, _ => true

theorem stable {cmd : Command α} (ok : localStep cmd = true)
    (step : Executes δ h cmd h' result) : h'.contexts.tail = h.contexts.tail := by
  cases step <;> first | rfl | contradiction

end Segment
namespace Indexed
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- A persistent index over an arbitrary initial store. The fallback
can contain any cells, including host-chosen sparse or very large ids. -/
structure Index (α : Type u) where
  base : Nat → Option α
  writes : Std.TreeMap Nat α := {}

def Index.read (t : Index α) (i : Nat) : Option α :=
  match t.writes[i]? with
  | some x => some x
  | none => t.base i

def Index.write (t : Index α) (i : Nat) (x : α) : Index α :=
  {t with writes := t.writes.insert i x}

theorem Index.read_write (t : Index α) (i j : Nat) (x : α) :
    (t.write i x).read j = if j = i then some x else t.read j := by
  simp only [read,write,Std.TreeMap.getElem?_insert]
  by_cases eq : j = i
  · simp [eq]
  · simp [eq,Ne.symm eq]

/-- A display choice is stable for each pair of exact UTF-16 strings.
The base is unconstrained, including on malformed surrogate sequences. -/
structure Displays where
  base : JSString → JSString → Option JSString
  writes : Std.TreeMap UInt64 (List ((Units × Units) × JSString)) := {}

def Displays.bucket (d : Displays) (k : UInt64) :=
  d.writes[k]?.getD []

def Displays.read (d : Displays) (s f : JSString) : Option JSString :=
  let pair := (s.val,f.val)
  match (d.bucket (hash pair)).lookup pair with
  | some x => some x
  | none => d.base s f

def Displays.choose (d : Displays) (s f value : JSString) : Displays :=
  let pair := (s.val,f.val)
  let k := hash pair
  {d with writes := d.writes.insert k ((pair,value) :: d.bucket k)}

theorem Displays.read_choose (d : Displays) (s f value x y : JSString) :
    (d.choose s f value).read x y =
      if x = s ∧ y = f then some value else d.read x y := by
  by_cases hit : x = s ∧ y = f
  · rcases hit with ⟨rfl,rfl⟩
    simp [read,choose,bucket]
  · have miss : (x.val,y.val) ≠ (s.val,f.val) :=
      fun pair => hit ⟨Subtype.ext (congrArg Prod.fst pair),Subtype.ext (congrArg Prod.snd pair)⟩
    by_cases collision : hash (s.val,f.val) = hash (x.val,y.val) <;>
      simp [read,choose,bucket,Std.TreeMap.getElem?_insert,collision,List.lookup,beq_eq_false_iff_ne.mpr miss,hit]

structure Tables where
  cells : Index MethodCache.Entry
  records : Index Environment
  suspended : Index (Option GeneratorFrame)
  displays : Displays

def initial (h : Heap) : Tables :=
  ⟨⟨fun i => (h.objects ⟨i⟩).map MethodCache.enter,{}⟩,⟨fun i => h.envs ⟨i⟩,{}⟩,⟨fun i => some (h.generators ⟨i⟩),{}⟩,
   ⟨h.escapedPatterns,{}⟩⟩

structure Valid (t : Tables) (h : Heap) : Prop where
  objects : ∀ o : ObjectId, (t.cells.read o.id).map MethodCache.Entry.cell = h.objects o
  envs : ∀ i : EnvId, t.records.read i.id = h.envs i
  frames : ∀ g : ObjectId, (t.suspended.read g.id).join = h.generators g
  patterns : t.displays.read = h.escapedPatterns

theorem start (h : Heap) : Valid (initial h) h := by
  constructor
  · intro i; simp only [initial,Index.read]; simp; cases h.objects i <;> rfl
  · intro i; simp [initial,Index.read]
  · intro i; simp [initial,Index.read]
  · funext x y; simp [initial,Displays.read,Displays.bucket]

def install (t : Tables) (h : Heap) (ok : Valid t h) : Heap :=
  {h with
    objects := fun o => (t.cells.read o.id).map MethodCache.Entry.cell
    envs := fun i => t.records.read i.id
    envsBounded := by
      obtain ⟨N, free⟩ := h.envsBounded
      exact ⟨N, fun i le => (ok.envs i).trans (free i le)⟩
    generators := fun g => (t.suspended.read g.id).join
    escapedPatterns := t.displays.read}

theorem Valid.same (ok : Valid t h) : install t h ok = h := by
  have obj : (fun o : ObjectId => (t.cells.read o.id).map MethodCache.Entry.cell) = h.objects := funext ok.objects
  have env : (fun i : EnvId => t.records.read i.id) = h.envs := funext ok.envs
  have frames : (fun g : ObjectId => (t.suspended.read g.id).join) = h.generators := funext ok.frames
  have patterns := ok.patterns
  unfold install
  cases h
  simp only at obj env frames patterns
  simp only [Heap.mk.injEq, obj, env, frames, patterns, and_self]

def update (t : Tables) : {α : Type} → Command α → Outcome α → Tables
  | _, .write o c, _ =>
    {t with cells := t.cells.write o.id (MethodCache.update c t.cells.writes[o.id]?)}
  | _, .newIntrinsic o c, _ | _, .newObject c, .ok o =>
    {t with cells := t.cells.write o.id (MethodCache.enter c)}
  | _, .newGlobalEnv i g, _ => {t with records := t.records.write i.id (.global g)}
  | _, .writeEnv i e, _ | _, .newEnv e, .ok i => {t with records := t.records.write i.id e}
  | _, .discardGenerator g, _ => {t with suspended := t.suspended.write g.id none}
  | _, .escapePattern slots, .ok value =>
    {t with displays := t.displays.choose slots.source slots.flags value}
  | _, _, _ => t

def direct : {α : Type} → Command α → Bool
  | _, .replaceContexts .. => true
  | _, cmd => Segment.localStep cmd

private theorem objId (j : Nat) (o : ObjectId) : ObjectId.mk j = o ↔ j = o.id := by
  cases o; simp

private theorem envId (j : Nat) (o : EnvId) : EnvId.mk j = o ↔ j = o.id := by
  cases o; simp

def Tables.store (t : Tables) (g : ObjectId) (frame : Option GeneratorFrame) : Tables :=
  {t with suspended := t.suspended.write g.id frame}

theorem Valid.store (ok : Valid t h) (g : ObjectId) (frame : Option GeneratorFrame) :
    Valid (t.store g frame) (h.storeFrame g frame) := by
  refine ⟨ok.objects,ok.envs,?_,ok.patterns⟩
  intro i
  cases i
  simp only [Tables.store,Index.read_write,Heap.storeFrame,objId,← ok.frames]
  split <;> rfl

theorem Valid.next {cmd : Command α} (ok : Valid t h) (localCmd : direct cmd)
    (step : Executes δ h cmd f out) : Valid (update t cmd out) f := by
  cases step <;> try first | exact ⟨ok.objects,ok.envs,ok.frames,ok.patterns⟩ | contradiction
  case discardGenerator g => exact ok.store g none
  case escapePattern =>
    refine ⟨ok.objects,ok.envs,ok.frames,?_⟩
    funext x y
    simp only [update,Displays.read_choose,ok.patterns]
  all_goals
    constructor <;> try exact ok.patterns
  all_goals
    intro i <;> cases i <;>
      simp [update,Index.read_write,Heap.set,← ok.objects,← ok.envs,← ok.frames,objId,envId,apply_ite (Option.map MethodCache.Entry.cell),MethodCache.enter,MethodCache.update]


/-- A hit in the starting heap does not yet have a persistent thunk.
Remember it on the first call. Subsequent writes always install fresh
entries, even when the receiver identity is unchanged. -/
def remember (t : Tables) (o : ObjectId) (v : MethodCache.Entry) : Tables :=
  match v.cell.flavor with
  | .function _ =>
    if t.cells.writes.contains o.id then t
    else {t with cells := t.cells.write o.id v}
  | _ => t

theorem Valid.remembered (ok : Valid t h) (o : ObjectId) (v : MethodCache.Entry)
    (hit : h.objects o = some v.cell) : Valid (remember t o v) h := by
  unfold remember
  split
  · split
    · exact ok
    · refine ⟨?_,ok.envs,ok.frames,ok.patterns⟩
      intro i
      cases i
      rw [Index.read_write]
      split
      · rename_i eq
        rw [← objId] at eq
        rw [eq,hit]; rfl
      · exact ok.objects _
  · exact ok

def entry (ok : Valid t h) (o : ObjectId) (c : Cell) (hit : h.objects o = some c) :
    {v : MethodCache.Entry // v.cell = c} :=
  match found : t.cells.read o.id with
  | none => ⟨MethodCache.enter c,rfl⟩
  | some v => ⟨v,by
      have eq := (ok.objects o).trans hit
      rw [found] at eq
      exact Option.some.inj eq⟩

/-- The updates made by a suspended segment. The table may always
be restarted from the exact resulting heap, even for an opaque call. -/
structure Delta (h f : Heap) where
  apply : Tables → Tables
  valid : ∀ {t}, Valid t h → Valid (apply t) f

namespace Delta

def empty : Delta h h := ⟨id,fun ok => ok⟩

def reset (h f : Heap) : Delta h f := ⟨fun _ => initial f,fun _ => start f⟩

def append (a : Delta h m) (b : Delta m f) : Delta h f :=
  ⟨fun t => b.apply (a.apply t),fun ok => b.valid (a.valid ok)⟩

def localChange {cmd : Command α} (safe : Segment.localStep cmd = true)
    (proof : Executes δ h cmd f out) : Delta h f :=
  ⟨fun t => update t cmd out,fun ok => ok.next (by cases cmd <;> first | rfl | exact safe) proof⟩

def save (h : Heap) (g : ObjectId) (frame : Option GeneratorFrame) :
    Delta h (h.storeFrame g frame) :=
  ⟨fun t => t.store g frame,fun ok => ok.store g frame⟩

def enter (h : Heap) (g : ObjectId) (ctx : ExecutionContext) :
    Delta h (h.beginGenerator g ctx) :=
  ⟨fun t => t.store g none,fun ok => ⟨ok.objects,ok.envs,(ok.store g none).frames,ok.patterns⟩⟩

def restore (f : Heap) (stack : ContextStack) : Delta f {f with contexts := stack} :=
  ⟨id,fun ok => ⟨ok.objects,ok.envs,ok.frames,ok.patterns⟩⟩

def pause (f : Heap) (g : ObjectId) (stack : ContextStack) (frame : GeneratorFrame)
    (point : SuspensionPoint) : Delta f (f.pauseGenerator g stack frame point) :=
  ⟨fun t => t.store g (some frame),by
    intro t ok
    cases point <;> exact ⟨ok.objects,ok.envs,(ok.store g (some frame)).frames,ok.patterns⟩⟩

end Delta
end Indexed
end Ecma262.Runtime.Runner

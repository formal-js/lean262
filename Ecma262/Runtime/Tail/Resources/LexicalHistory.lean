module

public import Ecma262.Runtime.Tail.Resources.Lexical

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open Effects (released)
open InvariantAudit.Callable (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to value : ObjectId} {a : Arrow opts} {out : Outcome Value}
    {initial : Realm} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch initial opts host policy

/-- This is the actual heap at entry to the expression. The fresh
function record and the argument iterator have already been installed.
The generator's saved context has its own iterator identity and no link
to the activated lexical record. -/
theorem entered (h : Heap) (a : Arrow opts) (fn : ObjectId) (id : EnvId) (it : ObjectId) :
    let m := a.ready (short h) fn id it
    m.contexts = context a.home fn a.slots id :: inheritedFrame h.contexts ∧
    m.contexts.length ≤ 2 ∧
    getActiveScriptOrModule m.contexts =
      getActiveScriptOrModule (context a.home fn a.slots id :: h.contexts) ∧
    m.envs id = some (.function (.create fn true a.slots.scope none)) ∧
    m.objects it = some (CallableAudit.iteratorCell a.home) ∧
    m.generators it = some ⟨{realm := a.home,generator := some it,origin := a.slots.origin},
      fun _ => listIteratorBody a.home []⟩ := by
  intro m
  have live : m.envs id = some (.function
      (.create fn (a.slots.thisMode == .lexical) a.slots.scope none)) := EnvironmentRecords.at_store
  rw [a.shape.lexical] at live
  refine ⟨rfl,Nat.succ_le_succ (inherited h.contexts).1,
    (compressed_spec (context a.home fn a.slots id :: h.contexts)).2.2.active.symm,
    live,Heap.get_set ..,?_⟩
  simp only [m,Arrow.ready,CallableAudit.afterSetup,Heap.storeFrame,ite_true]

/-- The two lists record the *chosen*, rather than prescribed, fresh
identities. Each recursive constructor counts one successful tail
release. The terminal step also allocates, with no following release. -/
inductive Walk (δ : Dispatch) (table : Table opts) :
    Heap → ObjectId → List EnvId → List ObjectId → Heap → ObjectId → Prop
  | last {a : Arrow opts} {fn value : ObjectId} {h : Heap} {id it}
      (b : Bound table h fn a value) (stop : a.tail = false)
      (free : Fresh h id it)
      (run : Runs δ h (step table fn) (a.ready (short h) fn id it) (.ok (.inr (.object value)))) :
      Walk δ table h fn [id] [it] (a.ready (short h) fn id it) value
  | call {a : Arrow opts} {fn to value : ObjectId} {h m f : Heap} {id it ids its}
      (b : Bound table h fn a to) (tail : a.tail = true)
      (free : Fresh h id it)
      (run : Runs δ h (step table fn) m (.ok (.inl to)))
      (releasedHeap : m = released (a.ready (short h) fn id it))
      (releasedStack : m.contexts =
        ({realm := a.home,function := some fn,origin := a.slots.origin} : ExecutionContext)
          :: inheritedFrame h.contexts)
      (bounded : m.contexts.length ≤ 2)
      (rest : Walk δ table m to ids its f value) :
      Walk δ table h fn (id :: ids) (it :: its) f value

theorem Walk.repeat (w : Walk δ table h fn ids its f value) :
    Repeats δ h fn (step table) f (.ok (.object value)) := by
  induction w with
  | last _ _ _ run => exact .stop run
  | call _ _ _ run _ _ _ _ more => exact .more run more

/-- Stack compaction does not recycle observable allocation identities.
All chosen addresses were initially fresh, and stay present at exit. -/
theorem Walk.fresh (w : Walk δ table h fn ids its f value) :
    ids.Nodup ∧ its.Nodup ∧ Extends h f ∧
      (∀ i ∈ ids, h.envs i = none ∧ (f.envs i).isSome) ∧
      (∀ i ∈ its, h.objects i = none ∧ (f.objects i).isSome) := by
  induction w with
  | @last a fn value h id it b stop free run =>
    obtain ⟨_,_,_,env,obj,_⟩ := entered h a fn id it
    refine ⟨by simp,by simp,free.grows a fn _,?_,?_⟩
    · intro i mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨free.1,by rw [env];rfl⟩
    · intro i mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨free.2.1,by rw [obj];rfl⟩
  | @call a fn to value h m f id it ids its b tail free run eq _ _ rest ih =>
    obtain ⟨ni,nt,later,envs,objs⟩ := ih
    have first : Extends h m := by rw [eq];exact free.grows a fn _
    obtain ⟨_,_,_,env,obj,_⟩ := entered h a fn id it
    have objM : m.objects it = some (CallableAudit.iteratorCell a.home) := by rw [eq];exact obj
    have envM : m.envs id = some (.function (.create fn true a.slots.scope none)) := by rw [eq];exact env
    refine ⟨List.nodup_cons.mpr ⟨?_,ni⟩,List.nodup_cons.mpr ⟨?_,nt⟩,
      ⟨fun i c live => later.1 _ _ (first.1 i c live),fun i e live => later.2 _ _ (first.2 i e live)⟩,
      ?_,?_⟩
    · intro mem;have := (envs id mem).1.symm.trans envM;cases this
    · intro mem;have := (objs it mem).1.symm.trans objM;cases this
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨free.1,by rw [later.2 _ _ envM];rfl⟩
      refine ⟨?_,(envs i mem).2⟩
      cases live : h.envs i with
      | none => rfl
      | some e => have := (envs i mem).1.symm.trans (first.2 _ _ live);cases this
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨free.2.1,by rw [later.1 _ _ objM];rfl⟩
      refine ⟨?_,(objs i mem).2⟩
      cases live : h.objects i with
      | none => rfl
      | some c => have := (objs i mem).1.symm.trans (first.1 _ _ live);cases this

theorem Path.walk (p : Path table h fn n value)
    (run : Repeats δ h fn (step table) f out) :
    out = .ok (.object value) ∧
      ∃ ids its, ids.length = n+1 ∧ its.length = n+1 ∧ Walk δ table h fn ids its f value := by
  induction n generalizing fn h with
  | zero =>
    cases p with
    | last b stop =>
      obtain ⟨id,it,free,rfl,rfl⟩ := (b.stop_repeat stop).mp run
      exact ⟨rfl,[id],[it],rfl,rfl,.last b stop free
        ((b.stop_step stop).mpr ⟨_,_,free,rfl,rfl⟩)⟩
  | succ n ih =>
    cases p with
    | @call _ _ _ to a b tail rest =>
      obtain ⟨id,it,free,more⟩ := (b.more_repeat tail rest.live).mp run
      let m := released (a.ready (short h) fn id it)
      have path : Path table m to n value := rest.grows (free.grows a fn _)
      obtain ⟨rfl,ids,its,ei,et,w⟩ := ih path more
      have first : Runs δ h (step table fn) m (.ok (.inl to)) :=
        (b.call_step tail rest.live).mpr ⟨_,_,free,rfl,rfl⟩
      have ⟨_,size,stack,_⟩ := b.release tail rest.live first
      exact ⟨rfl,id::ids,it::its,by simp [ei],by simp [et],.call b tail free first rfl stack size w⟩

/-- Every finite ordinary invocation corresponds to exactly n compact
transfers, n+1 fresh environments and n+1 distinct argument iterators. -/
theorem Path.history (p : Path table h fn n value) :
    Runs machine h (target fn) f out ↔ out = .ok (.object value) ∧
      ∃ m ids its, ids.length = n+1 ∧ its.length = n+1 ∧
        Walk machine table h fn ids its m value ∧ f = atStack m h.contexts := by
  rw [p.equivalent,execute_iff]
  constructor
  · rintro ⟨m,run,eq⟩
    obtain ⟨same,ids,its,ei,et,w⟩ := p.walk run
    exact ⟨same,m,ids,its,ei,et,w,eq⟩
  · rintro ⟨rfl,m,_,_,_,_,w,eq⟩
    exact ⟨m,w.repeat,eq⟩

end Ecma262.Runtime.Tail.Resources.Lexical

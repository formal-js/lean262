module

public import Ecma262.Runtime.Tail.Resources.LexicalHistory
public import Ecma262.Runtime.EnvironmentRecords.Frame

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open Effects (released)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to : ObjectId} {a : Arrow opts} {out : Outcome Value}
    {initial : Realm} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Execution may update a record but cannot turn its identity back
into one eligible for NewFunctionEnvironment. This property concerns
the abstract store, independently of an implementation's garbage
collection strategy. -/
def Present (x y : EnvId → Option Environment) :=
  ∀ i, (x i).isSome → (y i).isSome

theorem Present.refl (x) : Present x x := fun _ => id

theorem Present.trans (l : Present x y) (r : Present y z) : Present x z :=
  fun i yes => r i (l i yes)

theorem Present.write (x : EnvId → Option Environment) (id : EnvId) (e : Environment) :
    Present x (fun i => if i = id then some e else x i) := by
  intro i yes
  dsimp only
  split
  · rfl
  · exact yes

theorem present {p : Program α} {answer : Outcome α} (run : Runs δ h p f answer) :
    Present h.envs f.envs := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Present a.envs b.envs)
    (motive_3 := fun {_} a _ b _ _ _ => Present a.envs b.envs)
    (motive_4 := fun a _ _ _ b _ => Present a.envs b.envs)
    (motive_5 := fun {_} a _ b _ _ => Present a.envs b.envs)
  all_goals try first
    | exact .refl _
    | assumption
    | exact .write _ _ _
    | apply Present.trans <;> assumption
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case saveGenerator => exact id
  case growBuffer allowed ih => cases allowed <;> exact ih

/-- A nonterminating tail fragment includes self recursion, mutual
recursion and any number of linking arrows before a cycle. Its
hypotheses are only about the initial store and the compiled syntax. -/
def Closed (table : Table opts) (h : Heap) (region : ObjectId → Prop) :=
  ∀ fn, region fn → ∃ a to, Bound table h fn a to ∧ a.tail = true ∧ region to

variable {region : ObjectId → Prop}

theorem Closed.grows (loop : Closed table h region) (ext : Extends h f) :
    Closed table f region := by
  intro fn yes
  obtain ⟨a,to,b,tail,next⟩ := loop fn yes
  exact ⟨a,to,b.grows ext,tail,next⟩

theorem Closed.live (loop : Closed table h region) (start : region fn) :
    ∃ c, h.objects fn = some c ∧ c.callable = true := by
  obtain ⟨a,to,b,_,_⟩ := loop fn start
  obtain ⟨c,found,_,_,yes⟩ := b.live
  exact ⟨c,found,yes⟩

theorem Closed.published (loop : Closed table h region) (start : region fn)
    (run : Runs machine h (target fn) f out) : Effects.PublishedResult out := by
  obtain ⟨_,_,b,_,_⟩ := loop fn start
  obtain ⟨_,_,_,_,actual,_⟩ := b.actual.mp run
  exact Effects.exposed actual

/-- Peel an actual nested [[Call]] from the finite big-step relation.
The fresh environment remains live during the recursive call. -/
theorem Closed.peel (loop : Closed table h region) (start : region fn)
    (run : Runs machine h (target fn) f out) :
    ∃ id next m last, h.envs id = none ∧ (m.envs id).isSome ∧ Extends h m ∧ region next ∧
      Runs machine m (target next) last out ∧ f = atStack last h.contexts := by
  obtain ⟨a,to,b,tail,next⟩ := loop fn start
  obtain ⟨id,it,last,free,work,back⟩ := b.actual.mp run
  let m := released (a.ready h fn id it)
  have grows : Extends h m := free.grows a fn _
  have room := loop.grows grows
  obtain ⟨c,found,yes⟩ := room.live next
  rw [tail] at work
  have stage {u res} :
      Runs machine (a.ready h fn id it) (CallableAudit.finish (statement a.home true)) u res ↔
        Runs machine m (target to) u res := call _ (b.lookup free) found yes
  have inner := (Effects.expose_iff (fun ran => room.published next (stage.mp ran))).mp work
  have added : m.envs id =
      some (.function (.create fn (a.slots.thisMode == .lexical) a.slots.scope none)) :=
    EnvironmentRecords.at_store
  exact ⟨id,to,m,last,free.1,by rw [added];rfl,grows,next,stage.mp inner,back⟩

theorem Closed.arbitrarily_many (loop : Closed table h region) (start : region fn)
    (run : Runs machine h (target fn) f out) (n : Nat) :
    ∃ ids : List EnvId, ids.length = n ∧ ids.Nodup ∧
      ∀ i ∈ ids, h.envs i = none ∧ (f.envs i).isSome := by
  induction n generalizing h f fn with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨id,next,m,last,free,allocated,grow,more,inner,rfl⟩ := loop.peel start run
    obtain ⟨ids,count,nd,changes⟩ := ih (loop.grows grow) more inner
    have absent : id ∉ ids := by
      intro mem
      rw [(changes id mem).1] at allocated
      cases allocated
    refine ⟨id::ids,by simp [count],List.nodup_cons.mpr ⟨absent,nd⟩,?_⟩
    intro j member
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨free,present inner _ allocated⟩
    refine ⟨?_,(changes j mem).2⟩
    cases eq : h.envs j with
    | none => rfl
    | some e => have := (changes j mem).1.symm.trans (grow.2 _ _ eq);cases this

/-- No finite outcome can satisfy ordinary invocation. This uses
bounded store change of every finite Runs derivation, not an upper
bound on the initial heap, allocation count or recursion depth. -/
theorem Closed.no_return (loop : Closed table h region) (start : region fn) :
    ¬ Runs machine h (target fn) f out := by
  intro run
  obtain ⟨n,limit⟩ := EnvironmentRecords.frame run
  obtain ⟨ids,count,nd,changes⟩ := loop.arbitrarily_many start run (n+1)
  have sub : ids ⊆ (List.range n).map EnvId.mk := by
    intro i mem
    refine List.mem_map.mpr ⟨i.id,List.mem_range.mpr ?_,rfl⟩
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨free,allocated⟩ := changes i mem
    rw [limit i ge,free] at allocated
    cases allocated
  have absurd := nd.length_le_of_subset sub
  rw [count,List.length_map,List.length_range] at absurd
  omega


theorem Closed.no_repeat (loop : Closed table h region) (start : region fn) :
    ¬ Runs δ h (execute table fn) f out := by
  intro work
  obtain ⟨m,repeatRun,_⟩ := execute_iff.mp work
  suffices ¬(Closed table h region ∧ region fn) from this ⟨loop,start⟩
  refine EnvironmentRecords.iterate (fun x state _ _ =>
    ¬(Closed table x region ∧ region state)) ?_ ?_ ?_ repeatRun
  · rintro h f fn val ran ⟨closed,inside⟩
    obtain ⟨a,to,b,tail,next⟩ := closed fn inside
    obtain ⟨_,_,_,_,eq⟩ := (b.call_step tail (closed.live next)).mp ran
    cases eq
  · rintro h f fn err ran ⟨closed,inside⟩
    obtain ⟨a,to,b,tail,next⟩ := closed fn inside
    obtain ⟨_,_,_,_,eq⟩ := (b.call_step tail (closed.live next)).mp ran
    cases eq
  · rintro h m f fn y out ran ih ⟨closed,inside⟩
    obtain ⟨a,to,b,tail,next⟩ := closed fn inside
    obtain ⟨id,it,free,rfl,eq⟩ := (b.call_step tail (closed.live next)).mp ran
    cases eq
    exact ih ⟨closed.grows (free.grows a fn _),next⟩

/-- A positive prefix consists of successful transfers and retains the
actual released stack at each boundary. -/
inductive Prefix (δ : Dispatch) (table : Table opts) :
    Heap → ObjectId → Nat → Heap → ObjectId → Prop
  | nil {h : Heap} {fn : ObjectId} : Prefix δ table h fn 0 h fn
  | cons {h m f : Heap} {fn to last : ObjectId} {n : Nat}
      (stage : Runs δ h (step table fn) m (.ok (.inl to)))
      (bound : m.contexts.length ≤ 2)
      (released : ∃ c, m.contexts.head? = some c ∧ c.function = some fn ∧
        c.lexical = none ∧ c.variableEnv = none ∧ c.privateEnv = none ∧ c.generator = none)
      (rest : Prefix δ table m to n f last) :
      Prefix δ table h fn (n+1) f last

/-- There is no exhaustion of an artificial recursion limit. The
prefix of each requested length leaves another valid entry with a
fresh supply of identities. -/
theorem Closed.prefix (δ : Dispatch) (loop : Closed table h region) (start : region fn)
    (room : Room h k) (n : Nat) :
    ∃ f last, Prefix δ table h fn n f last ∧ Closed table f region ∧
      region last ∧ Room f (k + n) := by
  induction n generalizing h fn k with
  | zero => exact ⟨_,_,.nil,loop,start,room⟩
  | succ n ih =>
    obtain ⟨a,to,b,tail,next⟩ := loop fn start
    have free := room k (Nat.le_refl _)
    let m := released (a.ready (short h) fn ⟨k⟩ ⟨k⟩)
    have run : Runs δ h (step table fn) m (.ok (.inl to)) :=
      (b.call_step tail (loop.live next)).mpr ⟨_,_,free,rfl,rfl⟩
    obtain ⟨_,bound,stack,_⟩ := b.release tail (loop.live next) run
    have closed : Closed table m region := loop.grows (free.grows a fn _)
    obtain ⟨f,last,prefixRun,still,inside,free'⟩ := ih closed next (room.next a fn m.contexts)
    rw [Nat.add_succ k n,← Nat.succ_add]
    refine ⟨_,_,.cons run bound ?_ prefixRun,still,inside,free'⟩
    rw [stack]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.Tail.Resources.Lexical

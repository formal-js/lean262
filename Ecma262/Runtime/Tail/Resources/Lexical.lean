module

public import Ecma262.Runtime.Tail.Resources.LexicalLoop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open Effects (released)
open InvariantAudit.Callable (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to value : ObjectId} {a : Arrow opts} {out : Outcome Value}
    {initial : Realm} {host : Host} {policy : Option Sort.Policy}

local notation "machine" => ecmaDispatch initial opts host policy

/-- A supply of fresh identities is only needed for constructive
existence. The equivalence in LexicalLoop is independent of this. -/
def Room (h : Heap) (k : Nat) := ∀ i, k ≤ i → Fresh h ⟨i⟩ ⟨i⟩

theorem Room.next (room : Room h k) (a : Arrow opts) (fn : ObjectId) (t : ContextStack) :
    Room (atStack (a.ready (short h) fn ⟨k⟩ ⟨k⟩) t) (k+1) := by
  intro i high
  obtain ⟨env,obj,gen⟩ := room i (by omega)
  have diff : i ≠ k := by omega
  simp only [Fresh,atStack,Arrow.ready,CallableAudit.afterSetup,Heap.set,Heap.storeFrame,
    CallableAudit.frame,InvariantAudit.Callable.push,EnvironmentRecords.store,
    ObjectId.mk.injEq,EnvId.mk.injEq,diff,ite_false,short,env,obj,gen,and_self]

theorem Path.completed (p : Path table h fn n value)
    (run : Repeats δ h fn (step table) f out) :
    out = .ok (.object value) ∧ f.contexts.length ≤ 2 := by
  induction n generalizing fn h with
  | zero =>
    cases p with
    | last b stop =>
      obtain ⟨id,it,_,rfl,rfl⟩ := (b.stop_repeat stop).mp run
      exact ⟨rfl,Nat.succ_le_succ (inherited h.contexts).1⟩
  | succ n ih =>
    cases p with
    | @call _ _ _ to a b tail rest =>
      obtain ⟨id,it,free,more⟩ := (b.more_repeat tail rest.live).mp run
      exact ih (rest.grows (free.grows a fn _)) more

theorem Path.exists_run (δ : Dispatch) (p : Path table h fn n value) (room : Room h k) :
    ∃ f, Repeats δ h fn (step table) f (.ok (.object value)) := by
  induction n generalizing fn h k with
  | zero =>
    cases p with
    | last b stop => exact ⟨_,(b.stop_repeat stop).mpr ⟨_,_,room k (Nat.le_refl _),rfl,rfl⟩⟩
  | succ n ih =>
    cases p with
    | @call _ _ _ to a b tail rest =>
      have free := room k (Nat.le_refl _)
      let m := released (a.ready (short h) fn ⟨k⟩ ⟨k⟩)
      have next : Path table m to n value := rest.grows (free.grows a fn _)
      obtain ⟨f,run⟩ := ih next (room.next a fn m.contexts)
      exact ⟨f,(b.more_repeat tail rest.live).mpr ⟨_,_,free,run⟩⟩

theorem Path.realized (p : Path table h fn n value) (room : Room h k) :
    ∃ f, Runs machine h (target fn) f (.ok (.object value)) ∧
      Runs machine h (execute table fn) f (.ok (.object value)) ∧ f.contexts = h.contexts := by
  obtain ⟨m,run⟩ := p.exists_run machine room
  have compact : Runs machine h (execute table fn) (atStack m h.contexts) (.ok (.object value)) :=
    execute_iff.mpr ⟨m,run,rfl⟩
  exact ⟨_,p.equivalent.mpr compact,compact,rfl⟩

/-- At every tail transfer the new environment was allocated with
the closure's captured scope as its outer record. It remains in the
heap, but the released frame no longer holds lexical, variable or
private environment pointers. -/
theorem Bound.release (b : Bound table h fn a to) (tail : a.tail = true)
    (live : ∃ c, h.objects to = some c ∧ c.callable = true)
    (run : Runs δ h (step table fn) f (.ok (.inl next))) :
    next = to ∧ f.contexts.length ≤ 2 ∧
      f.contexts = ({realm := a.home, function := some fn, origin := a.slots.origin} : ExecutionContext) :: inheritedFrame h.contexts ∧
      ∃ id, h.envs id = none ∧
        f.envs id = some (.function (.create fn true a.slots.scope none)) := by
  obtain ⟨id,it,free,rfl,eq⟩ := (b.call_step tail live).mp run
  cases eq
  refine ⟨rfl,Nat.succ_le_succ (inherited h.contexts).1,rfl,id,free.1,?_⟩
  have newEnv : (a.ready (short h) fn id it).envs id =
      some (.function (.create fn (a.slots.thisMode == .lexical) a.slots.scope none)) :=
    EnvironmentRecords.at_store
  rw [a.shape.lexical] at newEnv
  exact newEnv

end Ecma262.Runtime.Tail.Resources.Lexical

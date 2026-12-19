module

public import Ecma262.Runtime.Tail.Resources.BranchHistory

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open InvariantAudit.Callable (context)
open Effects (released)
open Lexical (atStack short Room)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {fn g obj : ObjectId} {s : FunctionSlots}
  {id : EnvId} {δ : Dispatch} {n k : Nat} {ids : List EnvId}
local notation "machine" => ecmaDispatch initial opts host policy

theorem Space.retains (room : Space h id g obj) (live : h.envs j = some e) :
    (stage h r fn s id g obj n).envs j = some e := by
  have ne : j ≠ id := by intro eq;rw [eq,room.env] at live;contradiction
  exact (EnvironmentRecords.elsewhere ne).trans ((EnvironmentRecords.elsewhere ne).trans
    ((EnvironmentRecords.elsewhere ne).trans live))

theorem Walk.retains (path : Walk δ r fn s h n ids f) (live : h.envs j = some e) :
    f.envs j = some e ∧ j ∉ ids := by
  induction path with
  | zero link room run =>
    refine ⟨room.retains live,?_⟩
    rintro (_|_)
    · rw [room.env] at live
      contradiction
    · contradiction
  | @succ h id g obj n ids f link room run more ih =>
    have ne : j ≠ id := by intro eq;rw [eq,room.env] at live;contradiction
    obtain ⟨final,unseen⟩ := ih (room.retains (r := r) (fn := fn) (s := s) (n := n+1) live)
    exact ⟨final,by simp [ne,unseen]⟩

/-- Every activation has its own newly initialized parameter record. The
sequence of bindings is the exact countdown, and all previous records are
preserved by subsequent steps. -/
theorem Walk.parameters (path : Walk δ r fn s h n ids f) :
    ids.length = n+1 ∧ ids.Nodup ∧
    ∀ i id, ids[i]? = some id →
      f.envs id = some (.function (filled fn s (count (n-i)))) := by
  induction path with
  | zero link room run =>
    refine ⟨rfl,by simp,?_⟩
    rintro (_|i) id found
    · cases found;exact EnvironmentRecords.at_store
    · simp at found
  | @succ h id g obj n ids f link room run more ih =>
    have active : (released (stage h r fn s id g obj (n+1))).envs id =
        some (.function (filled fn s (count (n+1)))) := EnvironmentRecords.at_store
    obtain ⟨final,unseen⟩ := more.retains active
    refine ⟨by simp [ih.1],List.nodup_cons.mpr ⟨unseen,ih.2.1⟩,?_⟩
    rintro (_|i) j found
    · cases found;exact final
    simp only [Nat.succ_sub_succ_eq_sub]
    exact ih.2.2 i j found

/-- The concrete generator stack used when binding the sole parameter.
Both the intrinsic next method and the saved generator add a temporary
context. Neither context occurs at expression entry. -/
def temporary (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g : ObjectId) (n : Nat) :=
  let ctx := context r fn s id
  let m := begin (short h) r fn s id g (count n)
  let start := PromiseAudit.entered r r.generatorNext m
  (GeneratorAudit.marked start g (listCell r) listSlots).beginGenerator g (parked ctx g)

structure Bounds (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (n : Nat) : Prop where
  active : (stage h r fn s id g obj n).contexts.length ≤ 2
  transient : (temporary h r fn s id g n).contexts.length ≤ 4
  same : Agreement (ready h r fn s id g obj (count n)).contexts
    (stage h r fn s id g obj n).contexts
  released : (Effects.released (stage h r fn s id g obj n)).contexts =
    ({realm := r,function := some fn,origin := s.origin} : ExecutionContext)
      :: inheritedFrame h.contexts

theorem bounds (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (n : Nat) : Bounds h r fn s id g obj n := by
  have bound := Nat.succ_le_succ (inherited h.contexts).1
  exact ⟨bound,Nat.succ_le_succ (Nat.succ_le_succ bound),
    (compressed_spec (context r fn s id :: h.contexts)).2.2,rfl⟩

/-- The bound holds at every recorded branch, including the terminating one.
The index is an offset in the actual list of fresh environments. -/
theorem Walk.each (path : Walk δ r fn s h n ids f) :
    ∀ i id, ids[i]? = some id → ∃ start g obj,
      let j := n-i
      let current := stage start r fn s id g obj j
      Bounds start r fn s id g obj j ∧ Entered current r fn s id j ∧
      match j with
      | 0 => Runs δ start (enter r s (target fn 0)) current (.ok (.inr (count 0)))
      | q+1 => Runs δ start (enter r s (target fn (q+1))) (released current)
          (.ok (.inl (target fn q))) := by
  induction path with
  | @zero h id g obj link room run =>
    rintro (_|i) j found
    · cases found
      exact ⟨h,g,obj,bounds ..,entered (link.stack _) (room.stack _) 0,run⟩
    · simp at found
  | @succ h id g obj n ids f link room run more ih =>
    rintro (_|i) j found
    · cases found
      exact ⟨h,g,obj,bounds ..,entered (link.stack _) (room.stack _) (n+1),run⟩
    simp only [Nat.succ_sub_succ_eq_sub]
    exact ih i j found

/-- For any nonnegative BigInt, both executions choose identical fresh
identities, perform exactly n tail transfers, restore the same caller, and
return 0n. The repeat body tests the actual binding each time. -/
theorem paired (cert : Compiled opts r s) (link : Linked h r fn s) (room : Room h k)
    (n : Nat) :
    ∃ ids f, Walk machine r fn s h n ids f ∧ ids.length = n+1 ∧ ids.Nodup ∧
      Runs machine h (invokeAt fn n) (atStack f h.contexts) (.ok (count 0)) ∧
      Runs machine h (execute r s fn (count n)) (atStack f h.contexts) (.ok (count 0)) := by
  obtain ⟨ids,f,path⟩ := make_walk (initial := initial) (host := host) (policy := policy)
    cert link room n
  exact ⟨ids,f,path,path.parameters.1,path.parameters.2.1,path.recursive cert h.contexts,path.loop⟩

end Ecma262.Runtime.Tail.Resources.Branch

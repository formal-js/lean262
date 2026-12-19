import Ecma262.Runtime.WeakContinuity
import Ecma262.Runtime.WeakModel.Liveness

namespace Checks.WeakContinuity

open Ecma262 Runtime WeakConstructors WeakProcessing WeakModel
open Runtime.WeakContinuity

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

def target : Value := .object ⟨0⟩
def victim : Value := .object ⟨1⟩
def ref : ObjectId := ⟨2⟩
def other : ObjectId := ⟨3⟩
def method : ObjectId := ⟨4⟩
def bare : Cell := {base := Ordinary.create none}
def weak (v : Value) := {bare with weakRefTarget := some (some v)}
def free : Heap := {objects := fun _ => none,envs := fun _ => none}
def builtin (r : Realm) := {bare with flavor := .builtin (.weak .deref), realm := some r, callable := true}
def start (r : Realm) : Heap :=
  (((((free.set ⟨0⟩ bare).set ⟨1⟩ bare).set ref (weak target)).set other (weak victim)).set
    method (builtin r))

def after (r : Realm) := keep (start r) target
def locked (r : Realm) :=
  (after r).set ref {weak target with base := (weak target).base.preventExtensions}
def finish (r : Realm) (good : Bool) :=
  clearHeap (locked r) [if good then victim else target] []

variable (r : Realm)

theorem entry : Runtime.WeakContinuity.Method r (start r) method :=
  ⟨builtin r,rfl,rfl,rfl,rfl⟩

theorem live : Slot (start r) ref (some target) := ⟨weak target,rfl,rfl⟩

theorem first :
    Runs (ecmaDispatch r) (start r) (call (.object method) (.object ref) [])
      (after r) (.ok target) := by
  rw [ordinary (entry r),hit (live r)]
  exact ⟨rfl,rfl⟩

theorem masked :
    Runs (obliviousDispatch (ecmaDispatch r) [target]) (start r) (call (.object method) (.object ref) [])
      (start r) (.ok .undefined) := by
  rw [oblivious (entry r),hit (live r)]
  simp

theorem invalid :
    Runs (obliviousDispatch (ecmaDispatch r) [target]) (start r) (call (.object method) target [])
      ((start r).set ⟨5⟩ (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object ⟨5⟩))) := by
  rw [oblivious (entry r),target,unbranded (o := ⟨0⟩) (c := bare) (h := start r) rfl rfl]
  exact ⟨⟨5⟩,rfl,rfl,rfl⟩

def env : JobSchedule.Environment := {
  dispatch := fun _ => ecmaDispatch r
  initial := fun _ => r
  prepare := fun _ _ => .done ()
  cleanup := fun _ _ => .done () }

def trace (good : Bool) : JobSchedule.Trace := {
  clock := fun _ => .zero
  heap := fun n a => if a = 0 then match n with
      | 0 => after r
      | 1 => locked r
      | _ => finish r good
    else free
  issued := fun _ => none
  begins := fun _ => none
  evaluatingCode := fun _ _ => False }

variable (good : Bool)

theorem schedule : JobSchedule.RunJobs (env r) (trace r good) where
  monotone _ _ := Nat.le_refl _
  valid _ _ impossible := by cases impossible
  future _ _ impossible := by cases impossible
  once _ _ _ _ impossible := by cases impossible
  executes _ _ impossible := by cases impossible
  exclusive _ _ _ _ _ _ impossible := by cases impossible.1
  fifo _ _ _ _ _ _ impossible := by cases impossible.1
  queues n a _ := by
    have pending : (trace r good).pending n a = [] := by
      simp [JobSchedule.Trace.pending,trace]
    rw [JobSchedule.Trace.agrees,pending]
    by_cases agent : a = 0
    · subst a
      rcases n with _|_|n <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · simp only [trace,ite_eq_right agent]
      exact ⟨rfl,rfl,rfl,rfl⟩

def site : Query.Site := ⟨Names.shared,(env r).dispatch,0,r⟩
def program := (site r).code (some (.deref (.object ref) fun _ => .quiet))

theorem dead : ¬Live (program r) ((trace r true).heap 1) [victim] := by
  rw [program,Query.live_iff]
  rintro (⟨a,v,mem,held⟩|observed)
  · have eq : v = victim := List.mem_singleton.mp mem
    subst v
    by_cases here : a = 0
    · subst a
      change victim ∈ [target] at held
      exact (by decide : victim ∉ [target]) held
    · simp [trace,here,free] at held
  · unfold Query.seenAny at observed
    have atRef : (((trace r true).heap 1) (site r).agent).objects ref =
        some {weak target with base := (weak target).base.preventExtensions} := rfl
    simp only [Query.evaluate,Query.dereference,atRef,Option.map_some,
      weak,Query.refResult] at observed
    split at observed <;> simp at observed

def sweep : Sweep (program r) ((trace r true).heap 1) where
  targets := [victim]
  distinct := by simp
  allowed := by intro v yes; cases List.mem_singleton.mp yes; exact .inl rfl
  dead := dead r
  requests _ := []
  registrations := by simp [eligible]

def batch : Batch (trace r true) 1 2 (program r) where
  sweep := sweep r
  possible _ _ := False
  posted _ := []
  subset _ := .slnil
  exactPosts _ _ := by simp
  ticket _ _ := 1
  fresh _ _ _ _ no := by cases no
  ordered _ _ _ _ _ no := by cases no
  targetOrder _ _ _ _ _ _ _ _ no := by cases no
  interval := Nat.lt_succ_self _
  issue _ _ no := by cases no
  only _ _ _ _ no := by cases no
  atomic _ _ _ := ⟨rfl,fun _ no => no⟩
  finish := by
    funext a
    by_cases eq : a = 0
    · subst a; rfl
    · simp only [Sweep.clear,trace,ite_eq_right eq]
      rfl


def hooks (cert : Option (Batch (trace r good) 1 2 (program r))) :
    HostHooks (env r) (trace r good) Query.State where
  jobs := schedule r good
  synchronous _ _ := True
  executing _ _ _ := trivial
  inJob _ _ _ := trivial
  clear _ _ := False
  reset _ _ no := no.elim
  between _ _ _ _ start := by cases start.1
  retained n a _ := by
    refine ⟨[],?_⟩
    rw [List.append_nil]
    by_cases agent : a = 0
    · subst a; rcases n with _|_|n <;> rfl
    · simp only [trace,ite_eq_right agent]
  names := .shared
  controlAt _ := program r
  batch n m p b := n = 1 ∧ m = 2 ∧ p = program r ∧
    ∃ scheduled, cert = some scheduled ∧ HEq b scheduled
  sameProgram _ _ _ _ recorded := by
    obtain ⟨_,_,rfl,_⟩ := recorded
    exact ⟨rfl,rfl,rfl⟩
  disjoint _ _ _ _ _ _ _ _ one two := by
    obtain ⟨rfl,rfl,rfl,b,eq,first⟩ := one
    obtain ⟨rfl,rfl,rfl,c,eq',second⟩ := two
    cases Option.some.inj (eq.symm.trans eq')
    exact .inr (.inr ⟨rfl,rfl,rfl,first.trans second.symm⟩)
  provenance _ _ _ no := by cases no

def goodHooks := hooks r true (some (batch r))
def badHooks := hooks r false none

/-- Actual [[PreventExtensions]] of the WeakRef in the otherwise
ordinary interval preceding the collector's atomic step. -/
theorem change :
    Work (ecmaDispatch r) (after r) (invoke ref .prevent) (locked r) (.ok true) := by
  have found : (after r).objects ref = some (weak target) := rfl
  refine .invoke found (body := saveChange ref (weak target)
    (true,(weak target).base.preventExtensions)) ?_
    (Work.saved found (true,(weak target).base.preventExtensions)) .done
  rfl

theorem interval : Steps (goodHooks r) 0 0 2 := by
  refine .collect (b := batch r) (.work .refl (change r)) ?_
  exact ⟨rfl,rfl,rfl,_,rfl,HEq.rfl⟩

/-- The collection clears the second reference. It leaves the saved
method callable and the first target visible despite the base update. -/
theorem sequence :
    Slot (finish r true) other none ∧
    Runs (ecmaDispatch r) (finish r true) (call (.object method) (.object ref) [])
      (keep (finish r true) target) (.ok target) := by
  constructor
  · obtain ⟨c,found,cleared,_⟩ :=
      (sweep r).all_aliases_cleared (fun _ => []) (v := victim) (a := 0) (o := other)
        (c := weak victim) (List.mem_singleton.mpr rfl) rfl
    exact ⟨c,found,cleared rfl⟩
  · exact (read_again (entry r) (first r) (by decide) (interval r)
      (fun _ _ _ => trivial) [] _ _).mpr ⟨rfl,rfl⟩

/-- A schedule alone is weaker than an execution. With no queue
activity it admits an unexplained loss of a target even while that
same identity remains kept. Both endpoint calls are actual Runs.
The spurious interval cannot have an execution certificate. -/
theorem scheduling_alone :
    (∀ z, (badHooks r).synchronous z 0) ∧
    (∀ z, target ∈ ((trace r false).heap z 0).keptAlive) ∧
    Runs (ecmaDispatch r) (start r) (call (.object method) (.object ref) [])
      ((trace r false).heap 0 0) (.ok target) ∧
    Runs (ecmaDispatch r) ((trace r false).heap 2 0)
      (call (.object method) (.object ref) []) (finish r false) (.ok .undefined) ∧
    ¬Steps (badHooks r) 0 0 2 := by
  have lost : Slot (finish r false) ref none := by
    refine ⟨clearCell [target] {weak target with base := (weak target).base.preventExtensions},
      rfl,?_⟩
    simp [clearCell,weak,clearTarget]
  have saved : Runtime.WeakContinuity.Method r (finish r false) method :=
    ⟨clearCell [target] (builtin r),rfl,rfl,rfl,rfl⟩
  have next : Runs (ecmaDispatch r) (finish r false)
      (call (.object method) (.object ref) []) (finish r false) (.ok .undefined) :=
    (ordinary saved).mpr ((empty lost).mpr ⟨rfl,rfl⟩)
  refine ⟨fun _ => trivial,?_,first r,next,?_⟩
  · intro z
    rcases z with _|_|z <;> exact List.mem_singleton.mpr rfl
  · intro spurious
    have falseResult := (read_again (entry r) (first r) (by decide)
      spurious (fun _ _ _ => trivial) [] _ _).mp next
    cases falseResult.2


theorem executed : Execution (goodHooks r) where
  work n a _ noBatch _ := by
    by_cases agent : a = 0
    · subst a
      rcases n with _|_|n
      · exact ⟨_,_,_,change r⟩
      · exact False.elim (noBatch ⟨_,_,batch r,rfl,rfl,rfl,_,rfl,HEq.rfl⟩)
      · exact ⟨Unit,.done (),_,.done⟩
    · refine ⟨Unit,.done (),.ok (),?_⟩
      simp only [trace,ite_eq_right agent]
      exact .done

theorem unaccounted : ¬Execution (badHooks r) := by
  intro e
  have cut (n : Nat) : Cut (badHooks r) n := by
    rintro _ _ _ _ ⟨_,_,_,_,eq,_⟩
    cases eq
  exact (scheduling_alone r).2.2.2.2 (e.steps 0 (by decide) (cut 0) (cut 2))

theorem second_iff (f : Heap) (out : Outcome Value) :
    Runs (ecmaDispatch r) (finish r true) (call (.object method) (.object ref) [])
      f out ↔ f = keep (finish r true) target ∧ out = .ok target := by
  have startCut : Cut (goodHooks r) 0 := fun _ _ _ _ _ => .inl (Nat.zero_le _)
  have stopCut : Cut (goodHooks r) 2 := by
    rintro _ _ _ _ ⟨_,rfl,_⟩
    exact .inr (Nat.le_refl _)
  exact (executed r).consistent (n := 0) (i := 2) (a := 0) (initial := r) (opts := {}) (host := {})
    (policy := none) rfl (entry r) (o := ref) (args := []) (v := target)
    (first r) (by decide) (by decide : 0 ≤ 2) startCut stopCut
    (fun _ _ _ => trivial) [] f out

end Checks.WeakContinuity

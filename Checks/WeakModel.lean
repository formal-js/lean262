import Ecma262.Runtime.WeakModel

namespace Checks.WeakModel
open Ecma262 Ecma262.Runtime Ecma262.Runtime.WeakProcessing Ecma262.Runtime.WeakModel

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell} {r : Realm}

theorem method_unchanged (δ : Dispatch) (xs : Targets) (m : Method α) :
    (obliviousDispatch δ xs).body h.contexts o c m = δ.body h.contexts o c m := rfl

theorem invalid_receiver (xs : Targets) (found : h.objects o = some c)
    (missing : c.weakRefTarget = none) :
    Runs δ h (prototypeDeref xs (.object o)) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,missing]
  exact .done

theorem cleanup_error_reported (found : h.objects o = some c) (home : c.realm = some r)
    (abrupt : Runs δ h (cleanupFinalizationRegistry o) h' (.error (.thrown err))) :
    Runs δ h (finalizationJob o) {h' with cleanupErrors := h'.cleanupErrors ++ [err]}
      (.ok ()) := by
  refine .step (.read found) ?_
  simp only [Program.bind,home]
  refine .step .resolve ?_
  apply Runs.bind_normal abrupt.capture
  exact .step .cleanupError .done

/- The program receives one of two weak references. Only after successfully
dereferencing it does the program observe the other identity in a strict
comparison. Obscuring either target separately allows an observation;
obscuring both closes both paths. -/
namespace Cycle

def target (b : Bool) : Value := .object ⟨b.toNat⟩
def ref (b : Bool) : ObjectId := ⟨b.toNat + 2⟩
def empty : Heap := {objects := fun _ => none,envs := fun _ => none}
def weak (b : Bool) : Cell := {base := Ordinary.create none,weakRefTarget := some (some (target b))}
def initial : Heap :=
  ((((empty.set ⟨0⟩ {base := Ordinary.create none}).set ⟨1⟩ {base := Ordinary.create none}).set
    (ref false) (weak false)).set (ref true) (weak true))
def world : World := fun a => if a = 0 then initial else empty

inductive Control where
  | choose | compare (b : Bool) | stop

def resume (b : Bool) : Outcome Value → Control
  | .ok (.object _) => .compare (!b)
  | _ => .stop

inductive Next : Control → Nat → Action → (Outcome Value → Control) → Prop
  | choose (b : Bool) : Next .choose 0 (.deref (.object (ref b))) (resume b)
  | compare (b : Bool) : Next (.compare b) 0 (.strict (target b) (target b)) (fun _ => .stop)

def code (δ : Dispatch) : Continuation Control where
  names := .shared
  dispatch := fun _ => δ
  current := .choose
  next := Next
  environment := fun _ _ _ _ => False
  observable := fun _ _ _ => True
  admits := fun t => ∃ n, t.control n = .stop

def pair := [target false,target true]

theorem in_pair (b : Bool) : target b ∈ pair := by cases b <;> decide

theorem found (b : Bool) : (world 0).objects (ref b) = some (weak b) := by cases b <;> rfl

theorem no_observations (future : Hypothetical (code δ) world pair t) (n : Nat) :
    t.control n = .stop ∨ (t.control n = .choose ∧ t.heaps n = world) := by
  induction n with
  | zero => exact .inr ⟨future.start,future.same⟩
  | succ n ih =>
    have advance := future.steps n
    unfold Advances at advance
    cases atN : t.action n with
    | none =>
      rw [atN] at advance
      obtain ⟨q,h⟩ := advance.resolve_right (fun no => no)
      rwa [q,h]
    | some op =>
      rw [atN] at advance
      obtain ⟨permitted,next,other,_⟩ := advance
      change Next _ _ _ _ at permitted
      rcases ih with done|⟨choose,same⟩
      · rw [done] at permitted
        cases permitted
      · rw [choose] at permitted
        obtain ⟨a,action,k,result⟩ := op
        simp only at permitted
        cases permitted with
        | choose b =>
          have obj : (t.heaps n 0).objects (ref b) = some (weak b) := by rw [same]; exact found b
          have masked := future.masked_result atN rfl obj rfl (in_pair b)
          exact .inl masked.2.2

theorem pair_not_live (δ : Dispatch) : ¬Live (code δ) world pair := by
  rintro (⟨a,v,_,kept⟩|⟨t,future,v,_,n,op,u,atN,used,_⟩)
  · unfold world at kept
    split at kept <;> contradiction
  · have advance := future.steps n
    unfold Advances at advance
    rw [atN] at advance
    have permitted : Next _ _ _ _ := advance.1
    rcases no_observations future n with done|⟨choose,_⟩
    · rw [done] at permitted
      cases permitted
    · rw [choose] at permitted
      obtain ⟨a,action,k,result⟩ := op
      simp only at permitted
      cases permitted
      exact used

def first (b : Bool) : Transition Control :=
  ⟨0,.deref (.object (ref (!b))),resume (!b),.ok (target (!b))⟩

def second (b : Bool) : Transition Control :=
  ⟨0,.strict (target b) (target b),fun _ => .stop,.ok (.boolean true)⟩

def after (b : Bool) : World :=
  fun a => if a = 0 then {initial with keptAlive := [target (!b)]} else empty

def path (b : Bool) : FutureTrace Control where
  control
    | 0 => .choose
    | 1 => .compare b
    | _+2 => .stop
  heaps
    | 0 => world
    | _+1 => after b
  action
    | 0 => some (first b)
    | 1 => some (second b)
    | _+2 => none

theorem singleton_path (δ : Dispatch) (b : Bool) :
    Hypothetical (code δ) world [target b] (path b) where
  start := rfl
  same := rfl
  admissible := ⟨2,rfl⟩
  steps := by
    intro n
    match n with
    | 0 =>
      refine ⟨Next.choose (!b),?_,?_,?_⟩
      · cases b <;> rfl
      · intro a ne
        change a ≠ 0 at ne
        simp [world,path,after,ne]
      · refine .step (.read (found (!b))) ?_
        cases b <;> exact .step .derefTarget .done
    | 1 =>
      refine ⟨Next.compare b,rfl,fun _ _ => rfl,?_⟩
      cases b <;> exact .done
    | _+2 => exact .inl ⟨rfl,rfl⟩

theorem singleton_live (δ : Dispatch) (b : Bool) : Live (code δ) world [target b] :=
  .inr ⟨path b,singleton_path δ b,target b,.head _,1,second b,target b,rfl,.inl rfl,trivial,rfl⟩

def sweep (δ : Dispatch) : Sweep (code δ) world where
  targets := pair
  distinct := by decide
  allowed := by
    intro v mem
    simp [pair] at mem
    rcases mem with rfl|rfl <;> exact .inl rfl
  dead := pair_not_live δ
  requests := fun _ => []
  registrations := by simp [eligible]

theorem clear_cycle (δ : Dispatch) :
    let out := (sweep δ).clear (fun _ => [])
    Collect (asValidFuture (code δ)) world out ∧
    ∀ b, ∃ c, (out 0).objects (ref b) = some c ∧ c.weakRefTarget = some none := by
  refine ⟨(sweep δ).shared_step rfl _ (by simp) (by simp),?_⟩
  intro b
  obtain ⟨d,hd,cleared,_⟩ := (sweep δ).all_aliases_cleared (fun _ => []) (v := target b)
    (in_pair b) (found b)
  exact ⟨d,hd,cleared rfl⟩

theorem not_individually_live (δ : Dispatch) (b : Bool) :
    ¬IndividuallyLive (code δ) world (target b) :=
  fun h => pair_not_live δ (h pair (sweep δ).allowed (in_pair b))

end Cycle

section Jobs
variable {env : JobSchedule.Environment} {t : JobSchedule.Trace} {Q : Type}
    (host : HostHooks env t Q) {first after : Nat} {p : Continuation Q} {b : Batch t first after p}

theorem distinct_requests (a : Nat) (o : ObjectId) (i j : Nat) (ne : i ≠ j)
    (left : (o,i) ∈ b.posted a) (right : (o,j) ∈ b.posted a) :
    b.ticket a (o,i) ≠ b.ticket a (o,j) :=
  fun eq => ne (congrArg Prod.snd (b.fresh a a _ _ left right eq).2)

include host

theorem requests_run_serially (batch : host.batch first after p b) (a : Nat) (o : ObjectId)
    (i j : Nat) (different : i ≠ j)
    (left : (o,i) ∈ b.posted a) (right : (o,j) ∈ b.posted a) :
    ∃ n m d f, t.started n d (hostEnqueueFinalizationRegistryCleanupJob a o) ∧
      t.started m f (hostEnqueueFinalizationRegistryCleanupJob a o) ∧
      (d.finish ≤ m ∨ f.finish ≤ n) := by
  obtain ⟨l,possibleL⟩ := (b.exactPosts _ _).mp left
  obtain ⟨r,possibleR⟩ := (b.exactPosts _ _).mp right
  obtain ⟨n,d,hd,td,_⟩ := host.eventual_cleanup batch l possibleL
  obtain ⟨m,f,hf,tf,_⟩ := host.eventual_cleanup batch r possibleR
  have differentStarts : n ≠ m := by
    rintro rfl
    have eq := Option.some.inj (hd.1.symm.trans hf.1)
    exact distinct_requests a o i j different left right
      (td.symm.trans ((congrArg JobSchedule.Delivery.ticket eq).trans tf))
  refine ⟨n,m,d,f,hd,hf,?_⟩
  rcases Nat.lt_or_gt_of_ne differentStarts with before|before
  · exact .inl (host.jobs.exclusive _ _ _ _ _ _ hd hf rfl before)
  · exact .inr (host.jobs.exclusive _ _ _ _ _ _ hf hd rfl before)

theorem no_cleanup_during_synchronous_work (sync : host.synchronous n a) :
    ¬t.started n d (hostEnqueueFinalizationRegistryCleanupJob a o) :=
  fun launch => host.between _ _ _ _ launch sync

theorem non_interrupting_reset (sync : host.synchronous n a) : ¬host.clear n a :=
  fun clear => (host.reset _ _ clear).1 sync

end Jobs
end Checks.WeakModel

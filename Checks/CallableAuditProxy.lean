import Ecma262.Runtime.CallableAudit.History
import Ecma262.Runtime.Runner.Frontend
import Checks.CallableAuditHistory

namespace Checks.CallableAuditProxy
open Ecma262 Ecma262.Runtime Runtime.Invariants Runtime.InvariantAudit
open Runtime.CallableAudit Runtime.CallableAudit.Nested Runtime.CallableAudit.Traps
open Checks.CallableAuditHistory (target getterId setterId scope keyA arrowCell)
open Checks.CallableAudit (keyC)
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

def proxy : ObjectId := ⟨3⟩
def handler : ObjectId := ⟨4⟩
def unlocked : Property := ⟨.data .null true,true,true⟩
def frozen : Property := ⟨.data .null false,true,false⟩
def hook : Property := ⟨.data (.object setterId) false,true,false⟩
def keyB := key "B"

def subject (r : Realm) : Cell :=
  {arrowCell r (Checks.CallableAuditHistory.slots scope) with
    base := ((((Ordinary.create none).put keyA unlocked).put keyB frozen).put keyC unlocked).preventExtensions}

def methods : Cell :=
  {base := ((((Ordinary.create none).put (key "deleteProperty") hook).put
     (key "get") hook).put (key "set") hook).preventExtensions}

def start (r : Realm) : Heap :=
  {objects := fun i =>
    if i = target then some (subject r)
    else if i = setterId then some (arrowCell r (Checks.CallableAudit.slots scope))
    else if i = proxy then some (CollectionConstructors.proxyCell target handler (subject r))
    else if i = handler then some methods
    else none
   envs := fun i => if i = scope then some (.function Checks.CallableAudit.enclosing) else none}

def sample (k : Key) : Program (Outcome Bool × Option Property × Option Property) := do
  let response ← Program.capture (exposeThrow (← currentContext).realm (invoke proxy (.delete k)))
  return (response,← invoke proxy (.own keyA),← invoke proxy (.own keyC))

def run (r : Realm) (k : Key) :=
  Runner.evaluate (ecmaDispatch r) 64 {} {start r with contexts := [{realm := r}]} (sample k)

theorem sound (r : Realm) (k : Key) (answer : Outcome Bool × Option Property × Option Property)
    (ok : Runner.normal (run r k) = some answer) :
    ∃ h, Runs (ecmaDispatch r) {start r with contexts := [{realm := r}]} (sample k) h (.ok answer) :=
  Runner.normal_sound ok


theorem kind (r : Realm) : Callable.Kind {} (subject r) :=
  .function (s := Checks.CallableAuditHistory.slots scope) rfl rfl
    ⟨_,_,rfl,Checks.CallableAuditHistory.compiles r scope⟩

theorem link (r : Realm) : Link {} (start r) proxy target handler (subject r) := by
  refine ⟨⟨CollectionConstructors.proxyCell target handler (subject r),rfl,rfl,rfl⟩,?_,
    rfl,kind r,?_,methods,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro obj found
    have same : (start r).objects proxy =
        some (CollectionConstructors.proxyCell target handler (subject r)) := rfl
    rw [same] at found;cases found;exact fun _ => rfl
  intro k prop own
  simp only [subject,Ordinary.preventExtensions,Ordinary.put,Ordinary.create] at own
  split at own
  · cases own;exact True.intro
  split at own
  · cases own;exact True.intro
  split at own
  · cases own;exact True.intro
  contradiction

theorem deletionPlan (r : Realm) : Plan {} (start r) setterId := by
  refine .arrow (u := arrowCell r (Checks.CallableAudit.slots scope))
    (outer := Checks.CallableAudit.enclosing) (holder := target) (home := r)
    (need := fun _ => False) (allowed := fun _ => False)
    rfl rfl rfl rfl (Checks.CallableAudit.concise _) (Checks.CallableAudit.compiles r scope)
    rfl rfl (.erase _) (.stop (c := subject r) rfl (.inl (kind r)) ?_ rfl) (fun _ no => no.elim)
  intro k
  simp only [subject,Ordinary.preventExtensions,Ordinary.put,Ordinary.create]
  split <;> first | exact True.intro | skip
  split <;> first | exact True.intro | skip
  split <;> exact True.intro

theorem installed (r : Realm) (k : Key) : Hook {} (start r) handler (.delete k) setterId :=
  ⟨deletionPlan r,methods,true,rfl,rfl⟩

def entered (r : Realm) (k : Key) := afterSetup (start r) r setterId
  (Checks.CallableAudit.slots scope) [.object target,keyValue k] ⟨1⟩ ⟨5⟩
def removed (r : Realm) := {subject r with base := (subject r).base.remove keyC}
def last (r : Realm) (k : Key) :=
  {(entered r k).set target (removed r) with contexts := (start r).contexts}

theorem trap (r : Realm) (k : Key) :
    Runs (ecmaDispatch r) (start r) (applyTrap setterId target handler (.delete k))
      (last r k) (.ok (.boolean true)) := by
  apply (invoked (c := arrowCell r (Checks.CallableAudit.slots scope))
    (args := [.object target,keyValue k]) (recv := .object handler)
    (fn := setterId) (Checks.CallableAudit.concise scope) rfl rfl rfl
    (Checks.CallableAudit.compiles r scope)).mpr
  apply (delete_iff (outer := Checks.CallableAudit.enclosing) (holder := target)
    (p := unlocked) (Checks.CallableAudit.concise scope) rfl rfl rfl (kind r) rfl).mpr
  exact ⟨⟨1⟩,⟨5⟩,_,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem later (r : Realm) (k : Key) : Link {} (last r k) proxy target handler (removed r) := by
  obtain ⟨effect,_⟩ := (deletionPlan r).call (args := [.object target,keyValue k])
    (recv := .object handler) (trap r k)
  obtain ⟨z,ok,_⟩ := (link r).later effect.toMove
  have eq : (last r k).objects target = some (removed r) := rfl
  cases Option.some.inj (ok.found.symm.trans eq)
  exact ok

theorem raw (r : Realm) (k : Key) :
    Runs (ecmaDispatch r) (start r) (invoke proxy (.delete k)) (last r k)
      ((Attempt.delete k).finish r (removed r).base (.ok (.boolean true))) :=
  (action_iff (link r) (installed r k)).mpr ⟨_,_,trap r k,later r k,rfl⟩

theorem actual (r : Realm) :
    Runs (ecmaDispatch r) (start r) (invoke proxy (.delete keyC)) (last r keyC) (.ok true) ∧
    Runs (ecmaDispatch r) (start r) (invoke proxy (.delete keyA)) (last r keyA) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch r) (start r) (invoke proxy (.delete keyB)) (last r keyB) (.error (.fault .typeError)) :=
  ⟨raw r keyC,raw r keyA,raw r keyB⟩


theorem observe {r : Realm} {h : Heap} {c : Cell} {m : Method α}
    (link : Link {} h proxy target handler c) (query : Query m) {x : α}
    (unique : ∀ v, Answer h h target c m v → v = x) :
    realized r (ecmaDispatch r) ⟨h,h,normal proxy m x⟩ := by
  obtain ⟨v,run,answer,_⟩ := query.result (r := r) (host := {}) (policy := none) link
  obtain ⟨obj,live,_⟩ := link.active.live
  cases unique _ answer
  refine ⟨⟨?_,⟨_,live,?_⟩,Runs.expose_normal _ run.run⟩,?_⟩ <;>
    cases query <;> first | rfl | trivial

def events (r : Realm) : List Invocation :=
  let h := start r
  let f := last r keyC
  [⟨h,h,normal proxy .extensible false⟩,
   ⟨h,h,normal proxy (.own keyB) (some frozen)⟩,
   ⟨h,h,normal proxy (.own keyC) (some unlocked)⟩,
   ⟨h,f,normal proxy (.delete keyC) true⟩,
   ⟨f,f,normal proxy (.own keyC) none⟩,
   ⟨f,f,normal proxy .ownKeys [keyA,keyB]⟩]

/-- The history closes the proxy before observing a configurable
descriptor and a frozen descriptor. The call erases exactly C. The
final key list is checked against possible observations of the proxy
after the mutation, not merely against pre-existing ledger entries. -/
theorem observed (r : Realm) :
    Trace r (ecmaDispatch r) (fun _ => False) (start r) (events r) (last r keyC) ∧
      Traps.Result (ecmaDispatch r) initial proxy (subject r) (start r) (events r) (last r keyC) := by
  have call : realized r (ecmaDispatch r)
      ⟨start r,last r keyC,normal proxy (.delete keyC) true⟩ :=
    ⟨⟨rfl,⟨_,(link r).active.live.choose_spec.1,rfl⟩,Runs.expose_normal _ (actual r).1⟩,True.intro⟩
  have run : Trace r (ecmaDispatch r) (fun _ => False) (start r) (events r) (last r keyC) := by
    refine .cons (step := ⟨_,_,normal proxy .extensible false⟩)
      (.inl (observe (link r) .extensible (fun _ ans => ans.2))) ?_
    refine .cons (step := ⟨_,_,normal proxy (.own keyB) (some frozen)⟩)
      (.inl (observe (link r) (.own _) (fun _ ans => ans.2))) ?_
    refine .cons (step := ⟨_,_,normal proxy (.own keyC) (some unlocked)⟩)
      (.inl (observe (link r) (.own _) (fun _ ans => ans.2))) ?_
    refine .cons (.inl call) ?_
    refine .cons (step := ⟨_,_,normal proxy (.own keyC) none⟩)
      (.inl (observe (later r keyC) (.own _) (fun _ ans => ans.2))) ?_
    refine .cons (step := ⟨_,_,normal proxy .ownKeys [keyA,keyB]⟩)
      (.inl (observe (later r keyC) .keys ?_)) .nil
    intro _ ans
    apply ans.2.trans
    change (((((Ordinary.create none).put keyA unlocked).put keyB frozen).put keyC unlocked).preventExtensions.remove keyC).ownPropertyKeys = _
    decide +kernel
  refine ⟨run,(Traps.ecma_histories run (link r) ?_).1⟩
  intro step mem
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .query .extensible
  · exact .query (.own _)
  · exact .query (.own _)
  · exact .hook (installed r keyC)
  · exact .query (.own _)
  exact .query .keys

end Checks.CallableAuditProxy

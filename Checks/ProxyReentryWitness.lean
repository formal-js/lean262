import Ecma262.Runtime.ProxyReentry.Target
import Checks.CallableAuditRevo

namespace Checks.ProxyReentryWitness
open Ecma262 Ecma262.Runtime Runtime.Invariants Runtime.InvariantAudit
open Runtime.ProxyReentry Runtime.CallableAudit Runtime.CallableAudit.Traps
open Checks.CallableAuditHistory (target getterId setterId keyA)
open Checks.CallableAudit (keyC)
open Checks.CallableAuditProxy (proxy handler frozen)
open Checks.CallableAuditRevo (start subject removed successful route trap kind)
open Runtime.InvariantAudit.Inherited (OrdinaryAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def op : Attempt Bool := .delete keyC
def earlier : Invariants.History :=
  (({} : Invariants.History).learn .extensible false).learn (.own keyA) (some frozen)

def pick (caller r : Realm) : Event :=
  ⟨.lookup caller handler op.name,start r true,start r true,.ok (some setterId)⟩
def invokeTrap (caller r : Realm) : Event :=
  ⟨.callback ⟨caller,target,handler,setterId⟩ [keyValue keyC],start r true,
    successful r op,.ok (.boolean true)⟩
def inspect (r : Realm) : Event :=
  ⟨.query target (.own keyC),successful r op,successful r op,.ok none⟩
def events (caller r : Realm) := [pick caller r,invokeTrap caller r,inspect r]
def plan (caller : Realm) := order caller target handler op.name op.method

theorem atReturn (caller r : Realm) :
    OrdinaryAt (ecmaDispatch caller) (successful r op) target (removed r) := by
  obtain ⟨effect,_⟩ := (route caller r true op).callback.invokes _ _ _ _ (trap caller r op)
  obtain ⟨obj,hit,dispatch,_⟩ := effect.target rfl (kind r true)
  have same : (successful r op).objects target = some (removed r) := rfl
  cases Option.some.inj (hit.symm.trans same)
  exact .of_kind same dispatch

theorem actions (caller r : Realm) :
    Path (execute (ecmaDispatch caller)) (plan caller) (start r true) (successful r op)
      (.ok true) (events caller r) := by
  have live := route caller r true op
  have head : (pick caller r).real (execute (ecmaDispatch caller)) := live.selected.run
  have cb : (invokeTrap caller r).real (execute (ecmaDispatch caller)) := by
    change ProxyAudit.handler (ecmaDispatch caller) ⟨caller,target,handler,setterId⟩
      [keyValue keyC] _ _ _
    rw [← ProxyAudit.handler_eq]
    exact (call_invoke live.callback.active).mpr (trap caller r op)
  have own : (inspect r).real (execute (ecmaDispatch caller)) :=
    Conventions.method_iff.mp ((atReturn caller r).own keyC).run
  have checked : Path (execute (ecmaDispatch caller)) (conceal target keyC)
      (successful r op) (successful r op) (.ok ()) [inspect r] :=
    .next (.run (op := .query target (.own keyC)) (h := successful r op)
      (f := successful r op) (out := .ok none) own) (.done _ ())
  exact .next (.run (op := .lookup caller handler op.name) (act := execute (ecmaDispatch caller))
    (out := .ok (some setterId)) (h := start r true) (f := start r true) head)
    (.next (.done _ [keyValue keyC])
      (.next (.run (op := .callback ⟨caller,target,handler,setterId⟩ [keyValue keyC])
        (h := start r true) (f := successful r op) (out := .ok (.boolean true)) cb)
        (.next (k := fun _ => .ret true) checked (.done _ true))))

theorem proof_of_change (caller r : Realm) :
    Keeps target (start r true) (successful r op) := by
  obtain ⟨effect,_⟩ := (route caller r true op).callback.invokes _ _ _ _ (trap caller r op)
  intro c found
  have same : (start r true).objects target = some (subject r true) := rfl
  cases Option.some.inj (found.symm.trans same)
  obtain ⟨_,hit,_,preserved⟩ := effect.target same (kind r true)
  exact ⟨_,hit,preserved⟩

/-- The same true trap answer fails against the entry state. Its real
effect is to revoke and delete C. The saved target then reports no C,
and the call succeeds despite revocation and earlier observation of a
different frozen property on a non-extensible target. -/
theorem result (caller r : Realm) :
    op.allowed (subject r true).base true = false ∧
    Runs (ecmaDispatch caller) (start r true) (invoke proxy op.method) (successful r op) (.ok true) ∧
    earlier.accepts op.method (.ok true) = true ∧
    Revocation.Dead (successful r op) proxy getterId := by
  have path := actions caller r
  have active := (route caller r true op).active
  have c : Coherent earlier := ((ProxyReentry.initial.learn .extensible false).learn (.own keyA) (some frozen))
  have records : Records earlier (subject r true).base :=
    ((InvariantAudit.empty _).close rfl).observe (k := keyA) (p := frozen) rfl
  refine ⟨rfl,(paths active op.row).mpr ⟨_,path⟩,(fits_iff rfl).mp ?_,?_⟩
  · apply path.commitments c (c := subject r true) rfl records
    · intro e mem sample
      simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · contradiction
      · contradiction
      exact ⟨_,atReturn caller r⟩
    intro e mem
    simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact Keeps.refl _ _
    · exact proof_of_change caller r
    exact Keeps.refl _ _
  exact ((route caller r true op).callback.invokes _ _ _ _ (trap caller r op)).1.dead
end Checks.ProxyReentryWitness

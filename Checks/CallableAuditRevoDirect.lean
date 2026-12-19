import Checks.CallableAuditRevoHistory

namespace Checks.CallableAuditRevo.Direct
open Ecma262 Ecma262.Runtime Runtime.Invariants Runtime.InvariantAudit
open Runtime.CallableAudit Runtime.CallableAudit.Revocation Runtime.CallableAudit.Traps
open Checks.CallableAuditHistory (target getterId keyA)
open Checks.CallableAudit (keyC)
open Checks.CallableAuditProxy (proxy handler frozen)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

def keyD : Key := key "D"
def hook : Property := ⟨.data (.object getterId) true,true,true⟩
def traps : Cell :=
  {base := ((((Ordinary.create none).put (key "deleteProperty") hook).put
     (key "get") hook).put (key "set") hook).put (key "has") hook}

def h (r : Realm) := (start r true).set handler traps
def f (r : Realm) :=
  ProxyAudit.cleared (h r) getterId proxy (ProxyAudit.revoker r proxy) (wrapped r true)

theorem rev (r : Realm) :
    Armed (h r) proxy target handler getterId (wrapped r true) (ProxyAudit.revoker r proxy) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,_,rfl⟩

theorem direct (caller r : Realm) (q : Attempt α) {endHeap : Heap} {ans : Outcome α} :
    Runs (ecmaDispatch caller) (h r) (invoke proxy q.method) endHeap ans ↔
      endHeap = f r ∧ ans = q.finish caller (subject r true).base (.ok .undefined) := by
  have routed : Route (ecmaDispatch caller) caller (h r) proxy target handler getterId getterId q := by
    apply Route.data (handler := traps) (w := true) (e := true) (b := true)
      ⟨wrapped r true,rfl,rfl,rfl⟩ rfl rfl rfl _ (rev r).direct
    cases q <;> rfl
  exact direct_iff routed rfl (kind r true) (rev r)

/-- The revoker is itself the trap. Its undefined return is falsy,
so Set and Delete return false without consulting the frozen property.
Has cannot hide *even the configurable key* of this closed target. -/
theorem answers (caller r : Realm) (v : Value) :
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.has keyA)) (f r) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.has keyC)) (f r) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.has keyD)) (f r) (.ok false) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.get keyA v)) (f r) (.error (.fault .typeError)) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.get keyC v)) (f r) (.ok .undefined) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.set keyA v v)) (f r) (.ok false) ∧
    Runs (ecmaDispatch caller) (h r) (invoke proxy (.delete keyA)) (f r) (.ok false) :=
  ⟨(direct caller r (.has keyA)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.has keyC)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.has keyD)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.get keyA v)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.get keyC v)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.set keyA v v)).mpr ⟨rfl,rfl⟩,
   (direct caller r (.delete keyA)).mpr ⟨rfl,rfl⟩⟩

end Checks.CallableAuditRevo.Direct

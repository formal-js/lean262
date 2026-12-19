import Ecma262.Runtime.PromiseAudit
import Checks.RealmAudit

namespace Checks.PromiseAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseAudit
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmLayout (empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem globals (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧ Resolved r a.heap b.heap := by
  obtain ⟨a,b,ran,post⟩ := Checks.RealmAudit.postcondition p
  exact ⟨a,b,ran,Ecma262.Runtime.PromiseAudit.resolve post⟩

/-- Run the Promise stage with a fresh heap, then actually enter the
constructor through NewPromiseCapability. No pre-existing executor,
freshness witness, or premise concerning host callback results is needed. -/
theorem instantiate (p : Policies) (base : Nat) (caller : Realm) :
    let r := realm p base
    ∃ t : State, Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Properties r t.heap (base+129) ∧
      ∃ f, Runs (ecmaDispatch caller) t.heap (newPromiseCapability r (.object r.promiseConstructor))
        f (.ok ⟨⟨t.next+1⟩,⟨t.next+2⟩,⟨t.next+3⟩⟩) ∧
        Generated r f ⟨t.next⟩ ⟨t.next+1⟩ ⟨t.next+2⟩ ⟨t.next+3⟩ ⟨0⟩ ⟨1⟩ ∧
        Runs (ecmaDispatch caller) f (isPromise (.object ⟨t.next+1⟩)) f (.ok true) ∧
        f.contexts = t.heap.contexts := by
  intro r
  have fresh : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,ran,live⟩ := install_layout p base (Nat.le_refl _) rfl rfl fresh
  have clear := checkAll_clear _ _ _ _ fresh pass
  have free := space clear (by intro id; rw [frame pass]; rfl)
  obtain ⟨f,made,out,stack⟩ := live.ready.capability (caller := caller) (opts := {})
    (host := {}) (policy := none) free
  exact ⟨t,ran,live.properties,f,made,out,.step (.read out.pending) .done,stack⟩

variable {r caller : Realm} {h f : Heap} {o err : ObjectId} {id : RecordId} {δ : Dispatch}

theorem direct (live : Record r h) (free : h.objects err = none) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch caller) h (call (.object r.promiseConstructor) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  live.constructorAt.direct_call recv args free

theorem inherited_then (live : Record r h) (cell : h.objects o = some (initial r.promiseProto))
    (a b : Value) :
    ∃ fn, Runs (ecmaDispatch caller) h (get o (key "then")) h (.ok (.object fn)) ∧
      ∀ final out,
        Runs (ecmaDispatch caller) h (call (.object fn) (.object o) [a,b]) final out ↔
        Runs (ecmaDispatch caller) h
          (active r fn (PromiseFn.thenDo r (.object o) a b)) final out :=
  live.inherited_method cell (name := lit "then") (n := 2) (op := .thenDo)
    (.tail _ (.tail _ (.head _))) [a,b]

theorem species_result (live : Record r h) (cell : h.objects o = some (initial r.promiseProto)) :
    Runs (ecmaDispatch caller) h (speciesConstructor r o r.promiseConstructor) h
      (.ok r.promiseConstructor) := live.default_species cell _

theorem stale_second (old : h.promiseRecords id = some (.executor .undefined .null)) (a b : Value) :
    Runs δ h (promiseCapabilityExecutor id a b) h (.error (.fault .typeError)) :=
  (executor old a b).mpr (by simp)

theorem consumed (gone : h.promiseRecords id = some (.once none)) (x : Value) (side : Bool) :
    Runs δ h (promiseResolvingFunction r id side x) h (.ok .undefined) :=
  (repeat_resolution gone side x).mpr ⟨rfl,rfl⟩

theorem no_executor :
    Runs δ h (promiseConstructor r (some o) .undefined) h (.error (.fault .typeError)) :=
  not_callable .done

theorem no_target (exec : Value) :
    Runs δ h (promiseConstructor r none exec) h (.error (.fault .typeError)) := .done

theorem empty_result : result (.pending [] []) = none ∧
    result (.fulfilled .undefined) = some .undefined ∧
    result (.rejected .undefined) = some .undefined := ⟨rfl,rfl,rfl⟩

end Checks.PromiseAudit

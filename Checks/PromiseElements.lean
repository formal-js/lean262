import Ecma262.Runtime.PromiseElements.Failure

namespace Checks.PromiseElements
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseElements
open PromiseAudit ReferenceRecords ContainerIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 230000

def empty : Heap := {objects := fun _ => none, envs := fun _ => none}
def results : RecordId := ⟨1⟩
def gate : RecordId := ⟨2⟩
def other : RecordId := ⟨3⟩
def yes : ObjectId := ⟨1250⟩
def no : ObjectId := ⟨1251⟩
def record : ObjectId := ⟨1252⟩
def reasons : ObjectId := ⟨1253⟩
def cap : PromiseCapability := ⟨⟨1260⟩,⟨1261⟩,⟨1262⟩⟩

/-- Create both public closures. The thenable first calls rejection with
no arguments, then fulfillment with two. The second invocation cannot
replace the reason with a value, decrement the count, or allocate again. -/
theorem both (r caller : Realm) (v w : Value) :
    let h := store empty results (.results [.undefined] 1)
    let created := handlers h r cap results gate 0 yes no
    let before := bump created results [.undefined] 1
    let after := delivered before r results gate 0 1 [.undefined] record true .undefined
    Runs (ecmaDispatch caller) h (PromiseCombinators.callbacks r .allSettled cap results 0)
      created (.ok (yes,no)) ∧
    Runs (ecmaDispatch caller) before (call (.object no) .null []) after (.ok .undefined) ∧
    after.promiseRecords results = some (.results [.object record] 1) ∧
    after.promiseRecords gate = some (.called true) ∧
    after.objects record = some (result r true .undefined) ∧
    ∀ final out, Runs (ecmaDispatch caller) after (call (.object yes) v [v,w]) final out ↔
      final = after ∧ out = .ok .undefined := by
  intro h created before after
  have rejectedCode : Code r before no
      (.promiseClosure (.element .allSettled cap results gate 0 true)) :=
    (closure_entry (h := before) (r := r) (obj := no) (n := 1)
      (op := .element .allSettled cap results gate 0 true) rfl).code
  have fulfilledCode : Code r before yes
      (.promiseClosure (.element .allSettled cap results gate 0 false)) := by
    apply Entry.code (name := JSString.empty) (len := 1) (ctor := false)
    apply closure_entry
    exact rfl
  have free : before.objects record = none := rfl
  refine ⟨create_handlers _ _ _ _ rfl rfl rfl (by decide),?_,rfl,rfl,rfl,?_⟩
  · exact deliver (remaining := 0) (items := [.undefined]) rejectedCode rfl rfl
      (by decide) free .null []
  · intro final out
    exact after_delivery (remaining := 1) (items := [.undefined]) (reject := true)
      (v := .undefined) fulfilledCode (by decide) free

def ready (r : Realm) (v : Value) :=
  let h := close empty r cap.reject (.thunk v true) 0
  store (store (store h results (.results [.undefined,.undefined] 2))
    gate (.called false)) other (.called false)

/-- Deliver the second rejection, then the first after iteration has
finished. The installed capability's throw escapes. The collected reasons
are still [a,b], and the count is zero even on that abrupt path. -/
theorem reverse_any (r owner caller : Realm) (a b failure : Value) :
    let h := ready owner failure
    let m := updated (reserve h other) results [.undefined,.undefined] 1 b 1
    let z := updated (reserve m gate) results [.undefined,b] 0 a 0
    let f := rejected r z record reasons a b
    Runs (ecmaDispatch caller) h (promiseElement r .any cap results other 1 true b)
      m (.ok .undefined) ∧
    Runs (ecmaDispatch caller) m (promiseElement r .any cap results gate 0 true a)
      f (.error (.thrown failure)) ∧
    f.objects record = some (aggregate r reasons) ∧
    f.objects reasons = some (pairCell r a b) ∧
    f.promiseRecords results = some (.results [a,b] 0) ∧
    f.promiseRecords gate = some (.called true) ∧ f.promiseRecords other = some (.called true) := by
  intro h m z f
  have thrower : Code owner z cap.reject (.promiseClosure (.thunk failure true)) :=
    (closure_entry (h := z) (r := owner) (obj := cap.reject) (n := 0)
      (op := .thunk failure true) rfl).code
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · apply (pending (remaining := 0) (items := [.undefined,.undefined]) rfl rfl (by decide)).mpr
    exact ⟨_,b,⟨rfl,rfl⟩,rfl,rfl⟩
  · apply (last (items := [.undefined,b]) rfl rfl (by simp)).mpr
    exact ⟨_,a,⟨rfl,rfl⟩,reject_throws (cap := cap) thrower (err := record) (o := reasons)
      rfl rfl (by decide) r a b⟩

end Checks.PromiseElements

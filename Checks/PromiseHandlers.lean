import Ecma262.Runtime.PromiseHandlers.Settlement
import Ecma262.Runtime.PromiseHandlers.ThenableJob
import Ecma262.Runtime.PromiseHandlers.Recorder

namespace Checks.PromiseHandlers
open Ecma262 Runtime PromiseHandlers PromiseAudit ReferenceRecords
open ProxyAudit (revoker)

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {r caller : Realm} {opts : ScriptSyntax.Options}
local notation "dispatch" => ecmaDispatch caller opts

def empty : Heap := {objects := fun _ => none, envs := fun _ => none}
def o : ObjectId := ⟨1⟩
def g : ObjectId := ⟨2⟩
def p : ObjectId := ⟨3⟩
def u : ObjectId := ⟨4⟩
def t : ObjectId := ⟨5⟩
def a : ObjectId := ⟨6⟩
def b : ObjectId := ⟨7⟩
def recId : RecordId := ⟨0⟩

def recording (ctor : Value) : Cell :=
  {base := ((Ordinary.create none).put (key "constructor") ⟨.data ctor true,true,true⟩).put
      (key "then") ⟨.data (.object g) true,true,true⟩}

def receiver (r : Realm) (ctor : Value) :=
  let allocated := (empty.set o (recording ctor)).set g (closure r (.executor recId) 2)
  store allocated recId (.executor .undefined .undefined)

theorem recorder (ctor : Value) : Recorder r (receiver r ctor) o recId ctor := by
  have code : Code r (receiver r ctor) g (.promiseClosure (.executor recId)) :=
    (closure_entry (op := .executor recId) (n := 2) rfl).code
  exact ⟨⟨recording ctor,g,rfl,rfl,rfl,rfl,rfl,code⟩,stored ..⟩

/-- The exact argument order is visible to a custom then, even on a
non-promise whose constructor would fail the species check. -/
theorem null_constructor (v : Value) :
    Runs dispatch (receiver r .null) (PromiseFn.catchError r (.object o) v)
      (store (receiver r .null) recId (.executor .undefined v)) (.ok .undefined) ∧
    Runs dispatch (receiver r .null) (PromiseFn.finallyDo r (.object o) v)
      (receiver r .null) (.error (.fault .typeError)) :=
  (recorder .null).invalid v

theorem passthrough :
    Runs dispatch (receiver r .undefined) (PromiseFn.finallyDo r (.object o) (.object o))
      (store (receiver r .undefined) recId (.executor (.object o) (.object o))) (.ok .undefined) :=
  (recorder .undefined).identical (.inl ⟨_,recording .undefined,⟨_,rfl,rfl,rfl⟩,rfl,rfl⟩)

/-- The overridden then is permitted to return undefined. Both functions
were already created by that point and retained their original captures. -/
theorem captured_pair :
    let last := store (both (receiver r .undefined) r r.promiseConstructor g a b)
      recId (.executor (.object a) (.object b))
    Runs dispatch (receiver r .undefined) (PromiseFn.finallyDo r (.object o) (.object g))
      last (.ok .undefined) ∧ Handlers r last r.promiseConstructor g a b ∧
      last.promiseRecords recId = some (.executor (.object a) (.object b)) :=
  (recorder .undefined).distinct (fn := g) (a := a) (b := b)
    ⟨closure r (.executor recId) 2,rfl,rfl⟩ rfl rfl (by decide)

def revoking (r : Realm) : Cell :=
  {base := (((Ordinary.create none).put (key "constructor") ⟨.data (.object o) true,true,true⟩).put
    (key "then") ⟨.data (.object p) true,true,true⟩).put (.sym r.speciesSymbol)
      ⟨.accessor (some g) none,false,true⟩}

def proxy : Cell := {base := Ordinary.create none,flavor := .proxy (some (t,u)),callable := true}

def setup (r : Realm) :=
  let target := closure r (.thunk .null false) 0
  ((((empty.set t target).set u {base := Ordinary.create none}).set p proxy).set
    g (revoker r p)).set o (revoking r)

theorem ready : Revoking r (setup r) o p g (revoking r) proxy := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,rfl,rfl,⟨t,u,rfl⟩,rfl,rfl⟩
  · simp [revoking,Ordinary.put]; rfl
  · simp [revoking,Ordinary.put]
  · simp [revoking,Ordinary.put,key]

theorem species_order :
    let after := captured r (setup r) p g a b proxy
    Runs dispatch (setup r) (PromiseFn.finallyDo r (.object o) (.object p)) after
      (.error (.fault .typeError)) ∧ Handlers r after r.promiseConstructor p a b ∧
    after.objects p = some {proxy with flavor := .proxy none} :=
  ready.body (a := a) (b := b) rfl rfl (by decide)

def throwing (r : Realm) (side : Bool) :=
  let cb := closure r (.thunk .undefined true) 0
  (empty.set o cb).set a (closure r (.finallyDo r.promiseConstructor o side) 1)

theorem override_reason (side : Bool) :
    Runs dispatch (throwing r side) (call (.object a) .null [.string (lit "original")])
      (throwing r side) (.error (.thrown .undefined)) :=
  thrown (fn := o) (side := side) (ctor := r.promiseConstructor) (r := r)
    (closure_entry (n := 1) rfl).code (closure_entry (n := 0) rfl).code _ _

theorem restore_undefined (side : Bool) (this : Value) (args : List Value) :
    let h := empty.set a (closure r (.thunk .undefined side) 0)
    Runs dispatch h (call (.object a) this args) h
      (if side then .error (.thrown .undefined) else .ok .undefined) :=
  (restore_call (r := r) (side := side) (v := .undefined)
    (closure_entry (n := 0) rfl).code).mpr ⟨rfl,rfl⟩

end Checks.PromiseHandlers

module

public import Ecma262.Runtime.IteratorVisitAudit.Public
public import Ecma262.Runtime.ArrayFrom.Closing

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Identity
open ReferenceRecords
open ArrayFrom.Closing (Identity self record)
open WeakConstructors (Entry enter wrap)
open ReflectAudit (plain)
open DestructuringAudit.Fresh (data)
open ArgumentAudit (stepValue stepObject nextObject completed)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The next method is the actual iterator identity function. Thus
the same ordinary object serves as iterator and result, with done=false
and value=null. No special-purpose dispatch rules are introduced. -/
structure Source (r : Realm) (h : Heap) (o id cleanup : ObjectId) : Prop where
  identity : Identity r h id
  live : h.objects o = some (plain (self r id cleanup true))

variable {r : Realm} {h f : Heap} {o id ret fn : ObjectId} {args : List Value} {recv : Value}

theorem Source.entered (s : Source r h o id ret) (fn : ObjectId) :
    Source r (enter h r fn) o id ret := ⟨s.identity.after rfl,s.live⟩

theorem fixed_bind {p : Effect α} {v : α} (fixed : p h = success v h)
    (k : α → Effect β) : followed p k h = k v h := ReferenceRecords.followed_of_success fixed k

theorem fixed_exact {δ : Dispatch} {p : Program α} {v : α}
    (fixed : TemplateAudit.Exact δ h p h v) : run δ p h = success v h := by
  funext f out
  exact propext (fixed f out)

/-- Identity as a callback receives undefined for this. As a next
method it receives the iterator itself. Both calls preserve all state. -/
theorem identity_call (entry : Identity r h id) (recv : Value) (args : List Value) :
    dispatchCall (ecmaDispatch r) (.object id) recv args h = success recv h := by
  rw [←run_call]
  apply fixed_exact
  intro final out
  rw [entry.call_iff,wrap,GlobalAudit.restored]
  change (∃ m, Runs (ecmaDispatch r) (enter h r id)
    (exposeThrow r (.done recv)) m out ∧ final = {m with contexts := h.contexts}) ↔ _
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok]
    constructor
    · rintro ⟨_,done,rfl⟩; cases done; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩; cases eq; exact ⟨_,.done,rfl⟩
  | error e =>
    simp only [CollectionAbrupt.expose_error]
    constructor
    · rintro ⟨_,⟨_,_,bad,_⟩,_⟩; cases bad
    · rintro ⟨_,eq⟩; cases eq

theorem Source.read {k : Key} {v : Value} (s : Source r h o id ret)
    (prop : (self r id ret true).own k = some (data v)) :
    method (ecmaDispatch r) o (.get k (.object o)) h = success v h := by
  rw [←run_invoke]
  apply fixed_exact
  exact ProxyAudit.exact_data s.live ⟨rfl,fun _ => rfl⟩ prop _

theorem checked {op : Builtin} {name : JSString} {arity : Nat} {ctor : Bool}
    (entry : Entry r h fn op name arity ctor) :
    slot Cell.callable (.object fn) h = success true h := by
  obtain ⟨c,found,_,_,yes,_⟩ := entry.live
  funext final out
  apply propext
  rw [callable]
  simp [found,yes,success]

theorem Source.started {op : Builtin} {name : JSString} {arity : Nat} {ctor : Bool}
    (s : Source r h o id ret) (entry : Entry r h fn op name arity ctor) :
    start (ecmaDispatch r) r (.object o) (.object fn) h = success (record o id true) h := by
  rw [start,fixed_bind (checked entry),ite_eq_left rfl,ForOfAudit.fromObject,
    fixed_bind (s.read (k := key "next") (v := .object id) rfl)]
  rfl

theorem Source.yielded (s : Source r h o id ret) :
    stepValue (ecmaDispatch r) r (record o id true) h = success (some .null) h := by
  let it := record o id true
  have next : nextObject (ecmaDispatch r) it none h = success o h := by
    rw [nextObject]
    exact fixed_bind (identity_call s.identity (.object o) []) ArgumentAudit.expectObject
  have done : ArgumentAudit.completed (ecmaDispatch r) r o h = success false h := by
    rw [ArgumentAudit.completed,fixed_bind (s.read (k := key "done") (v := .boolean false) rfl)]
    rfl
  have step : stepObject (ecmaDispatch r) r it h = success (some o) h := by
    rw [stepObject,fixed_bind next,fixed_bind done]; rfl
  rw [stepValue,fixed_bind step]
  dsimp only
  rw [fixed_bind (s.read (k := key "value") (v := .null) rfl)]

end Ecma262.Runtime.IteratorVisitAudit.Identity

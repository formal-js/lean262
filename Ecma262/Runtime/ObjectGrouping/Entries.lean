module

public import Ecma262.Runtime.ObjectGrouping.Base

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping.Entries
open ReferenceRecords
open ArgumentAudit (sync run_sync stepValue run_take expectObject run_object_required)
open ArrayFrom (guarded guarded_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {it : IteratorRecord}
  {items adder raw value item : Value} {target : ObjectId} {e : Abrupt}

/-- What the builtin capturing target does when called. In particular it
does not use the receiver to choose its destination. -/
def add (δ : Dispatch) (r : Realm) (target : ObjectId) (raw value : Value) : Effect Value :=
  followed (convert δ r raw) fun k =>
  followed (ArrayFrom.define δ target k value) fun _ => success .undefined

theorem run_add : run δ (fromEntriesAdder r target raw value) = add δ r target raw value := by
  simp only [fromEntriesAdder,add,Bind.bind,pure,run_bind,run_done,
    ReflectAudit.key_step,ArrayFrom.run_define]

/-- On every item, validate the object, read both properties from that
object in order, then call the adder. Key conversion is inside this call. -/
def entry (δ : Dispatch) (target : ObjectId) (adder item : Value) : Effect (Unit ⊕ Unit) :=
  followed (expectObject item) fun o =>
  followed (method δ o (.get (key "0") (.object o))) fun k =>
  followed (method δ o (.get (key "1") (.object o))) fun v =>
  followed (dispatchCall δ adder (.object target) [k,v]) fun _ => success (.inl ())

def turn (δ : Dispatch) (r : Realm) (it : IteratorRecord) (target : ObjectId) (adder : Value)
    (_ : Unit) : Effect (Unit ⊕ Unit) :=
  followed (stepValue δ r it) fun
    | none => success (.inr ())
    | some v => guarded δ r it (entry δ target adder v)

def drain (δ : Dispatch) (r : Realm) (target : ObjectId) (items adder : Value) : Effect Value :=
  followed (followed (sync δ r items) fun it => collect (turn δ r it target adder) ()) fun _ =>
    success (.object target)

theorem run_drain :
    run δ (addEntriesFromIterable r target items adder) = drain δ r target items adder := by
  simp only [addEntriesFromIterable,consumeEntries,drain,Bind.bind,pure,run_bind,run_done,run_sync]
  apply congrArg (fun p : Effect Unit => followed p (fun _ => success (Value.object target)))
  apply congrArg (followed _)
  funext it
  apply run_collect
  intro u
  simp only [turn,run_bind,run_take]
  apply congrArg (followed _)
  funext v
  cases v
  · exact run_done _
  · simp only [consumeEntry,entry,Bind.bind,pure,get,run_guard,run_bind,run_done,
      run_invoke,run_object_required,run_call,OperatorsAudit.followed_assoc,followed_success]

/-- Object.fromEntries creates an ordinary object with %Object.prototype%,
and the fresh anonymous builtin with length 2, before requesting the
iterator. The function is invoked even if the key is already a string. -/
def steps (δ : Dispatch) (r : Realm) (items : Value) : Effect Value :=
  followed (SubstitutionAudit.require items) fun _ =>
  followed (allocate (ordinaryWithSlots (some r.objectProto) [])) fun target =>
  followed (allocate (builtinCell r (.fromEntriesAdder target) (some r.functionProto))) fun f =>
  followed (run δ (setFunctionLength f (.ofInt 2))) fun _ =>
  followed (run δ (setFunctionName f (.inl (.str JSString.empty)))) fun _ =>
    drain δ r target items (.object f)

theorem run_fromEntries : run δ (fromEntries r items) = steps δ r items := by
  simp only [fromEntries,steps,ordinaryObjectCreate,ordinaryObjectCreateWithSlots,
    createBuiltinFunction,pure,Bind.bind,run_bind,run_alloc,run_done,
    SubstitutionAudit.run_require,run_drain,OperatorsAudit.followed_assoc,followed_success]
  rfl

theorem next_iff : turn δ r it target adder () h final (.ok (.inl ())) ↔
    ∃ m item b o c k d v answer,
      stepValue δ r it h m (.ok (some item)) ∧
      expectObject item m b (.ok o) ∧
      method δ o (.get (key "0") (.object o)) b c (.ok k) ∧
      method δ o (.get (key "1") (.object o)) c d (.ok v) ∧
      dispatchCall δ adder (.object target) [k,v] d final (.ok answer) := by
  rw [turn,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · cases work.2
    · have act := guarded_ok.mp work
      simp only [entry,followed_ok] at act
      obtain ⟨_,_,obj,_,_,getK,_,_,getV,_,_,call,rfl,_⟩ := act
      exact ⟨_,_,_,_,_,_,_,_,_,take,obj,getK,getV,call⟩
  · rintro ⟨_,item,_,_,_,_,_,_,_,take,obj,getK,getV,call⟩
    exact ⟨_,some item,take,guarded_ok.mpr
      (.inl ⟨_,_,obj,.inl ⟨_,_,getK,.inl ⟨_,_,getV,.inl ⟨_,_,call,rfl,rfl⟩⟩⟩⟩)⟩

theorem done_iff : turn δ r it target adder () h final (.ok (.inr ())) ↔
    stepValue δ r it h final (.ok none) := by
  rw [turn,followed_ok]
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · obtain ⟨rfl,_⟩ := work; exact take
    · have act := guarded_ok.mp work
      simp [entry,followed_ok,success] at act
  · exact fun take => ⟨_,none,take,rfl,rfl⟩

theorem failed_iff :
    turn δ r it target adder () h final (.error e) ↔
      stepValue δ r it h final (.error e) ∨ ∃ m item,
        stepValue δ r it h m (.ok (some item)) ∧
        guarded δ r it (entry δ target adder item) m final (.error e) := by
  rw [turn,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,_|v,take,work⟩
    · cases work.2
    · exact ⟨_,_,take,work⟩
  · rintro ⟨_,v,take,bad⟩
    exact ⟨_,some v,take,bad⟩

theorem entry_error : entry δ target adder item h final (.error e) ↔
    expectObject item h final (.error e) ∨
    ∃ a o, expectObject item h a (.ok o) ∧
      (method δ o (.get (key "0") (.object o)) a final (.error e) ∨
      ∃ b k, method δ o (.get (key "0") (.object o)) a b (.ok k) ∧
        (method δ o (.get (key "1") (.object o)) b final (.error e) ∨
        ∃ c v, method δ o (.get (key "1") (.object o)) b c (.ok v) ∧
          dispatchCall δ adder (.object target) [k,v] c final (.error e))) := by
  simp [entry,followed_error,success]

end Ecma262.Runtime.ObjectGrouping.Entries

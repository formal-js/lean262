module

public import Ecma262.Runtime.DestructuringAudit.Object
public import Ecma262.Runtime.DestructuringAudit.Iterator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open ReferenceRecords ArgumentAudit

variable {δ : Dispatch} {r : Realm} {strict : Bool} {env : Option EnvId}
    {it : IteratorRecord} {h final : Heap} {array : ObjectId}

def appendValue (δ : Dispatch) (array : ObjectId) (index : Nat) (v : Value) : Effect Unit :=
  followed (run δ (indexKey index)) fun k => define δ array k v

/-- The natural index is converted with 𝔽 for every element. Beyond
the safe integer range these need not yield consecutive String keys. -/
theorem append_rounds (index : Nat) (v : Value) :
    appendValue δ array index v =
      followed (run δ (Program.issue (.format (Number.ofInt index) decimal))) fun digits =>
        define δ array (.str digits.val) v := by
  simp only [appendValue,indexKey,Bind.bind,pure,run_bind,run_done,followed_assoc,followed_success]

/-- The additional failed-definition case exposes a failed assertion
when a raw Dispatch does not supply the required fresh-array behavior.
The draft uses ! CreateDataPropertyOrThrow. This case is distinguished
from an iterator failure, which does set [[Done]]. -/
inductive Gather (δ : Dispatch) (r : Realm) (array : ObjectId) :
    IteratorRecord × Nat → Effect Result where
  | finished (done : current.done = true) :
      Gather δ r array (current,index) ini ini (.ok (current,.ok ()))
  | endOfInput (openIt : current.done = false)
      (last : stepValue δ r current ini after (.ok none)) :
      Gather δ r array (current,index) ini after (.ok (current.finish,.ok ()))
  | failed (openIt : current.done = false)
      (bad : stepValue δ r current ini after (.error err)) :
      Gather δ r array (current,index) ini after (.ok (current.finish,.error err))
  | failedDefinition (openIt : current.done = false)
      (item : stepValue δ r current ini mid (.ok (some value)))
      (write : appendValue δ array index value mid after (.error err)) :
      Gather δ r array (current,index) ini after (.ok (current,.error err))
  | more (openIt : current.done = false)
      (item : stepValue δ r current ini mid (.ok (some value)))
      (write : appendValue δ array index value mid stored (.ok ()))
      (tail : Gather δ r array (current,index+1) stored after out) :
      Gather δ r array (current,index) ini after out

private abbrev State := IteratorRecord × Nat

private def gather (r : Realm) (array : ObjectId) : State → Program (State ⊕ Result) :=
  fun (current,index) => do
    if current.done then return .inr (current,.ok ())
    let (next,out) ← current.stepValue r
    match out with
    | .error err => return .inr (next,.error err)
    | .ok none => return .inr (next,.ok ())
    | .ok (some v) =>
      let put : Program Unit := do createDataPropertyOrThrow array (← indexKey index) v
      if let .error err ← put.capture then return .inr (next,.error err)
      return .inl (next,index + 1)

private theorem run_gather (cur : IteratorRecord) (index : Nat) (op : cur.done = false) :
    run δ (gather r array (cur,index)) =
      inspect (stepValue δ r cur) fun
        | .error err => success (.inr (cur.finish,.error err))
        | .ok none => success (.inr (cur.finish,.ok ()))
        | .ok (some v) => inspect (appendValue δ array index v) fun
          | .error err => success (.inr (cur,.error err))
          | .ok () => success (.inl (cur,index+1)) := by
  simp only [gather,op,Bool.false_eq_true,ite_false,Bind.bind,pure]
  rw [run_bind,run_stepValue,reply,followed_inspect]
  congr 1
  funext answer
  rcases answer with err|(_|v)
  · exact run_done _
  · exact run_done _
  · simp only [record]
    rw [run_inspect,run_bind]
    simp only [run_define,appendValue]
    congr 1
    funext result
    cases result <;> exact run_done _

private theorem gather_iff {state : State} :
    Repeats δ h state (gather r array) final out ↔ Gather δ r array state h final out := by
  constructor
  · intro runs
    refine EnvironmentRecords.iterate (fun start state finish out =>
      Gather δ r array state start finish out) ?_ ?_ ?_ runs
    · rintro start finish ⟨cur,index⟩ result step
      change run δ _ _ _ _ at step
      cases op : cur.done with
      | true =>
        simp only [gather,op,ite_true,pure,run_done,success,Except.ok.injEq,Sum.inr.injEq] at step
        obtain ⟨rfl,rfl⟩ := step
        exact .finished op
      | false =>
        rw [run_gather cur index op] at step
        obtain ⟨mid,ans,read,tail⟩ := step
        rcases ans with err|(_|val)
        · obtain ⟨rfl,eq⟩ := tail
          cases eq; exact .failed op read
        · obtain ⟨rfl,eq⟩ := tail
          cases eq; exact .endOfInput op read
        · obtain ⟨_,e|_,written,rfl,eq⟩ := tail
          · cases eq; exact .failedDefinition op read written
          · cases eq
    · rintro start finish ⟨cur,index⟩ err step
      change run δ _ _ _ _ at step
      cases op : cur.done with
      | true => simp [gather,op,pure,run_done,success] at step
      | false =>
        rw [run_gather cur index op] at step
        obtain ⟨_,ans,_,tail⟩ := step
        rcases ans with err|(_|val)
        · obtain ⟨_,bad⟩ := tail; cases bad
        · obtain ⟨_,bad⟩ := tail; cases bad
        · obtain ⟨_,e|_,_,_,bad⟩ := tail <;> cases bad
    · rintro start mid finish ⟨cur,index⟩ next out step ih
      change run δ _ _ _ _ at step
      cases op : cur.done with
      | true => simp [gather,op,pure,run_done,success] at step
      | false =>
        rw [run_gather cur index op] at step
        obtain ⟨_,ans,read,tail⟩ := step
        rcases ans with err|(_|val)
        · obtain ⟨_,bad⟩ := tail; cases bad
        · obtain ⟨_,bad⟩ := tail; cases bad
        · obtain ⟨_,e|_,write,rfl,eq⟩ := tail
          · cases eq
          · cases eq; exact .more op read write ih
  · intro done
    induction done with
    | finished op =>
      apply Repeats.stop
      simp only [gather,op,ite_true]; exact .done
    | endOfInput op last =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [run_gather _ _ op]
      exact ⟨_,_,last,rfl,rfl⟩
    | failed op bad =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [run_gather _ _ op]
      exact ⟨_,_,bad,rfl,rfl⟩
    | failedDefinition op item write =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [run_gather _ _ op]
      exact ⟨_,_,item,_,_,write,rfl,rfl⟩
    | more op item write _ ih =>
      refine .more ?_ ih
      change run δ _ _ _ _
      rw [run_gather _ _ op]
      exact ⟨_,_,item,_,_,write,rfl,rfl⟩

theorem run_collect (it : IteratorRecord) (array : ObjectId) :
    run δ (Destructuring.collectRest r it array) = Gather δ r array (it,0) := by
  funext h final out
  apply propext
  change Runs δ h (Program.repeatFrom (it,0) (gather r array)) final out ↔ _
  exact Conventions.repeat_iff.trans gather_iff

theorem Gather.reply {state : IteratorRecord × Nat}
    (proof : Gather δ r array state h final out) :
    (∃ err, out = .ok (state.1,.error err) ∨ out = .ok (state.1.finish,.error err)) ∨
    out = .ok (state.1.finish,.ok ()) := by
  induction proof with
  | finished done =>
    right
    simp only [IteratorRecord.finish]
    congr
    rw [← done]
  | endOfInput => exact .inr rfl
  | failed => exact .inl ⟨_,.inr rfl⟩
  | failedDefinition => exact .inl ⟨_,.inl rfl⟩
  | more _ _ _ _ ih => exact ih

theorem gathered (result : Runs δ h (Destructuring.collectRest r it array) final
    (.ok (next,.ok ()))) : next = it.finish := by
  change run δ _ _ _ _ at result
  rw [run_collect] at result
  rcases result.reply with ⟨_,bad|bad⟩|eq <;> first | cases bad | cases eq; rfl

def restElement (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (t : PatternTarget) : Effect Result :=
  inspect (target δ r strict env t) fun
    | .error err => success (it,.error err)
    | .ok lhs =>
      followed (allocate {base := arrayBase (some r.arrayProto) 0, flavor := .array}) fun arr =>
      followed (Gather δ r arr (it,0)) fun
        | (last,.error err) => success (last,.error err)
        | (last,.ok ()) =>
          inspect (assign δ r env t lhs (.object arr)) fun result => success (last,result)

theorem run_restElement (it : IteratorRecord) (t : PatternTarget) :
    run δ (Destructuring.iteratorRest r strict env it t) =
      restElement δ r strict env it t := by
  have fresh : run δ (arrayCreate r 0) =
      allocate {base := arrayBase (some r.arrayProto) 0, flavor := .array} := run_alloc _
  simp only [Destructuring.iteratorRest,restElement,Bind.bind,pure,run_inspect,run_prepare]
  congr 1
  funext answer
  cases answer
  · exact run_done _
  · simp only [run_bind,fresh,run_collect]
    congr 1
    funext obj
    congr 1
    funext pair
    rcases pair with ⟨_,err|_⟩
    · exact run_done _
    · rw [run_inspect,run_store]
      simp only [run_done]

end Ecma262.Runtime.DestructuringAudit

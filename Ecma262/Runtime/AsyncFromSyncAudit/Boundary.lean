module

public import Ecma262.Runtime.AsyncFromSyncAudit.Prototype

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open ReferenceRecords ArgumentAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {h mid f : Heap} {r caller : Realm} {obj fn : ObjectId}
  {op : Op} {cap : PromiseCapability} {it : IteratorRecord} {value : Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem fallback (source : Value)
    (async : Runs (ecmaDispatch caller opts host policy) h
      (getMethod r source (.sym r.asyncIteratorSymbol)) mid (.ok none))
    (sync : Runs (ecmaDispatch caller opts host policy) mid (getSyncIterator r source) f (.ok it))
    (available : Installed r f n) (free : f.objects obj = none) :
    Runs (ecmaDispatch caller opts host policy) h (getIteratorByKind r source true)
      (f.set obj (wrapper r it)) (.ok ⟨obj,.object ⟨n⟩,false⟩) := by
  unfold getIteratorByKind
  apply Runs.bind_normal async
  exact Runs.bind_normal sync (create available free it).1

theorem no_named_constructor (r : Realm) (access : SharedAccess) :
    lit "AsyncFromSyncIterator" ∉ (globalConstructors r access).map Prod.fst ∧
    Intrinsic.AsyncFromSyncIteratorPrototype.globalName = none := by
  refine ⟨?_,by decide⟩
  let name := fun i : Intrinsic => lit i.name (by cases i <;> decide)
  have absent : lit "AsyncFromSyncIterator" ∉ Intrinsic.constructors.map name := by
    unfold name
    decide
  rw [globalConstructors,List.map_map]
  change lit "AsyncFromSyncIterator" ∉ access.bindings.map name
  unfold SharedAccess.bindings
  split
  · exact absent
  · intro mem
    obtain ⟨i,atEntry,eq⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨i,(List.mem_filter.mp atEntry).1,eq⟩)

def Returns (cap : PromiseCapability) (p : Effect Value) : Prop :=
  ∀ ⦃h f v⦄, p h f (.ok v) → v = .object cap.promise

private theorem follow {p : Effect α} {k : α → Effect Value}
    (each : ∀ x, Returns cap (k x)) : Returns cap (followed p k) := by
  intro h f v run
  obtain ⟨_,x,_,done⟩ := followed_ok.mp run
  exact each x done

private theorem inspected {p : Effect α} {k : Outcome α → Effect Value}
    (each : ∀ x, Returns cap (k x)) : Returns cap (inspect p k) := by
  rintro _ _ _ ⟨_,x,_,done⟩
  exact each x done

private theorem finish : Returns cap (success (.object cap.promise)) := by
  intro h f v run
  exact Except.ok.inj run.2

private theorem denied {e : Abrupt} : Returns cap (decline δ r cap e) :=
  follow (fun _ => follow (fun _ => finish))

private theorem checked {x : Outcome α} {k : α → Effect Value}
    (each : ∀ a, Returns cap (k a)) : Returns cap (check δ r cap x k) := by
  cases x with
  | error => exact denied
  | ok a => exact each a

theorem continuation_returns (flag : Bool) : Returns cap (continuation δ r obj cap it flag) := by
  unfold continuation
  refine inspected fun _ => checked fun done => inspected fun _ => checked fun value => ?_
  refine inspected fun _ => checked fun o => ?_
  unfold handlers
  refine follow fun yes => ?_
  split
  · exact follow (fun _ => follow (fun _ => finish))
  · exact follow (fun _ => finish)

private theorem forwarded {arg : Option Value} {flag : Bool} :
    Returns cap (relay δ r cap it fn arg flag) :=
  inspected fun _ => checked fun _ => continuation_returns flag

theorem body_returns (op : Op) (arg : Option Value) : Returns cap (op.effect δ r obj cap it arg) := by
  cases op with
  | next =>
    unfold Op.effect advance
    refine inspected fun x => ?_
    cases x with
    | ok => exact continuation_returns true
    | error => exact follow (fun _ => follow (fun _ => denied))
  | stop =>
    unfold Op.effect stop
    refine inspected fun _ => checked fun m => ?_
    cases m with
    | none => exact follow (fun _ => follow (fun _ => finish))
    | some => exact forwarded
  | interrupt =>
    unfold Op.effect interrupt
    refine inspected fun _ => checked fun m => ?_
    cases m with
    | none => exact inspected fun _ => checked fun _ => denied
    | some => exact forwarded

/-- In every successful call through actual dispatch the returned value
is the promise from the entry capability, across all possible effects
of user-supplied synchronous methods, getters and callback hooks. -/
theorem public_result (method : PromiseAudit.Code r h fn (.asyncIterator op.method)) {args : List Value}
    (execution : Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) (.object obj) args) f (.ok value)) :
    ∃ after cap, Runs (ecmaDispatch caller opts host policy) (PromiseAudit.entered r fn h)
      (newPromiseCapability r (.object r.promiseConstructor)) after (.ok cap) ∧
      value = .object cap.promise := by
  obtain ⟨_,_,after,cap,_,_,_,_,_,made,_,_,done,_⟩ := (public_iff method obj args).mp execution
  rw [←PromiseAudit.run_capability] at made
  exact ⟨after,cap,made,body_returns op args.head? done⟩

end Ecma262.Runtime.AsyncFromSyncAudit

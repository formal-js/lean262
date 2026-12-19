module

public import Ecma262.Runtime.InvariantAudit.Accessor
public import Ecma262.Runtime.ArrayCallbacks.Mutation
public import Ecma262.Runtime.ProxyAudit.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

open ArrayCallbacks.Mutation
open TemplateAudit (Exact)
open ArrayInstances (lengthProp)
open WeakConstructors (enter wrap)
set_option exponentiation.threshold 2200
variable {fn err : ObjectId} {w flag : Bool}
local notation "dispatch" => ecmaDispatch r

private theorem read_number (r : Realm) (v : Number) :
    ∃ n, toLength r.options (.number v) = .done n := by
  cases v <;> exact ⟨_,rfl⟩

theorem pair_receiver (found : h.objects o = some (pair w flag)) :
    Exact dispatch h (ArrayFn.receiver r (.object o)) h (o,2) := by
  have size : Exact dispatch h (Runtime.get o lengthKey) h (.number (.ofInt 2)) :=
    ProxyAudit.exact_data (k := lengthKey) (w := w) (e := false) (b := false)
      found ⟨rfl,fun _ => rfl⟩ rfl _
  obtain ⟨n,eq⟩ := read_number r (.ofInt 2)
  have length : Exact dispatch h (lengthOfArrayLike r o) h n.intForBits.toNat := by
    unfold lengthOfArrayLike
    apply Exact.bind size
    rw [eq]
    exact Exact.done _ _ _
  have exactLen : Exact dispatch h (ArrayFn.receiver r (.object o)) h (o,n.intForBits.toNat) :=
    Exact.bind (f := fun k => .done (o,k)) length (.done _ _ _)
  have same := (exactLen _ _).mp (receive found r)
  rw [(Prod.mk.inj (Except.ok.inj same.2)).2]
  exact exactLen

theorem key_one (δ : Dispatch) (h : Heap) :
    Exact δ h (indexKey 1) h (key "1") := by
  intro f out
  change ReferenceRecords.run _ _ _ _ _ ↔ _
  rw [ArrayCallbacks.run_name (by decide)]
  constructor
  · rintro ⟨eq,k,rfl,⟨s,rfl,spell⟩⟩
    obtain ⟨t,one,digits⟩ := ArrayCallbacks.Sparse.one
    exact ⟨eq,congrArg Except.ok ((congrArg Key.str (Subtype.ext (spell.trans digits.symm))).trans one.symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,_,rfl,ArrayCallbacks.Sparse.one⟩

theorem delete_one (found : h.objects o = some (pair w flag)) :
    Exact dispatch h (deletePropertyOrThrow o (key "1")) (h.set o (deleted w flag)) () := by
  have act : Exact dispatch h (invoke o (.delete (key "1"))) (h.set o (deleted w flag)) true := by
    intro final out
    rw [run_body (prog := saveChange o _ ((pair w flag).base.delete (key "1"))) (ecma r {} {} none)
      found ⟨rfl,rfl,rfl,rfl⟩ rfl]
    exact ArrayInstances.write_iff found (deleted w flag).base true
  exact Exact.bind (f := fun b => if b then .done () else .raise .typeError) act (.done _ _ _)


theorem length_rejected {out : Outcome Unit}
    (found : h.objects o = some (deleted false flag))
    (run : Runs dispatch h (ArrayFn.setLength o 1) f out) :
    f = h ∧ out = .error (.fault .typeError) := by
  have denied : Exact dispatch h
      (invoke o (.set lengthKey (ArrayFn.number 1) (.object o))) h false := by
    intro last answer
    have plain : Plain (deleted false flag) := ⟨rfl,rfl,rfl,rfl⟩
    rw [run_body (prog := ordinarySet o lengthKey (ArrayFn.number 1) (.object o))
        (ecma r {} {} none) found plain rfl]
    simp only [ordinarySet,Bind.bind,pureStep (m := .own lengthKey)
      (x := (deleted false flag).base.own lengthKey) (ecma r {} {} none) found plain rfl]
    exact ArrayInstances.done_iff
  simp only [ArrayFn.setLength,Runtime.set,Bind.bind,ProxyAudit.exact_bind denied] at run
  cases run
  exact ⟨rfl,rfl⟩

/-- Invert every finite run of pop on the ordinary, non-writable length
fixture. The last index was deleted before the failing length write. -/
theorem failed_body {out : Outcome Value} (found : h.objects o = some (pair false flag))
    (run : Runs dispatch h (ArrayFn.pop r (.object o)) f out) :
    f = h.set o (deleted false flag) ∧ out = .error (.fault .typeError) := by
  have last : Exact dispatch h (Runtime.get o (key "1")) h (.boolean flag) :=
    ProxyAudit.exact_data (k := key "1") (w := true) (e := true) (b := true)
      found ⟨rfl,fun _ => rfl⟩ rfl _
  simp only [ArrayFn.pop,Bind.bind,ProxyAudit.exact_bind (pair_receiver (r := r) found),
    show (2 : Nat) ≠ 0 by decide,ite_false,show (2 : Nat)-1 = 1 by decide,
    ProxyAudit.exact_bind (key_one dispatch h),ProxyAudit.exact_bind last,
    ProxyAudit.exact_bind (delete_one (r := r) found)] at run
  obtain ⟨m,res,attempt,tail⟩ := Conventions.steps_iff.mp run
  obtain ⟨rfl,rfl⟩ := length_rejected (Heap.get_set h o (deleted false flag)) attempt
  cases tail
  exact ⟨rfl,rfl⟩

/-- Array.prototype.pop, installed as the getter of another object,
receives the original receiver. A freshly thrown TypeError does not
roll back the successful deletion. -/
theorem failed_get {out : Outcome Value} (found : h.objects o = some (pair false flag))
    (entry : Pop r h fn) :
    Runs dispatch h (call (.object fn) (.object o) []) f out ↔
      ∃ i, h.objects i = none ∧ f = failed r h o i flag ∧ out = .error (.thrown (.object i)) := by
  rw [entry.call_iff,wrap,GlobalAudit.restored]
  change (∃ m, Runs dispatch (enter h r fn)
    (exposeThrow r (ArrayFn.pop r (.object o))) m out ∧ _) ↔ _
  constructor
  · rintro ⟨_,run,rfl⟩
    cases out with
    | ok =>
      have bad := (failed_body (h := enter h r fn) found (BufferConstructors.exposed_ok.mp run)).2
      contradiction
    | error err =>
      obtain ⟨u,raw,act,pub⟩ := CollectionAbrupt.expose_error.mp run
      obtain ⟨rfl,eq⟩ := failed_body (h := enter h r fn) found act
      cases eq
      obtain ⟨i,free,rfl,rfl⟩ := pub
      have ne : i ≠ o := by rintro rfl; rw [Heap.get_set] at free; contradiction
      rw [Heap.get_other _ _ _ _ ne] at free
      exact ⟨i,free,rfl,rfl⟩
  · rintro ⟨i,free,rfl,rfl⟩
    have act := (entry.call_iff (initial := r) (opts := {}) (host := {}) (policy := none)).mp
      (rejected found entry free [])
    exact GlobalAudit.restored.mp act


theorem pop_callback (found : h.objects o = some (pair false flag))
    (entry : Pop r h fn) : Callback dispatch h (some fn) (.object o) [] := by
  obtain ⟨u,live,_,_,yes,_⟩ := entry.live
  refine ⟨(callable_some _ _).mpr ⟨u,live,yes⟩,?_⟩
  rintro _ eq _ _ run
  cases eq
  obtain ⟨i,free,rfl,rfl⟩ := (failed_get found entry).mp run
  have ne : i ≠ o := by rintro rfl; rw [found] at free; contradiction
  have change : Effects h (h.set o (deleted false flag)) :=
    .edit found (.delete (key "1"))
  have space : (h.set o (deleted false flag)).objects i = none :=
    (Heap.get_other _ _ _ _ ne).trans free
  exact ⟨change.trans (.alloc space _),by simp⟩

def getterEvent (r : Realm) (h : Heap) (t o err : ObjectId) (k : Key) (flag : Bool) : Invocation :=
  ⟨h,failed r h o err flag,thrown t (.get k (.object o)) (.object err)⟩

/-- A genuine abrupt access from any ledger consistent with the starting
heap. Arbitrary earlier observations on other objects survive as well. -/
theorem pop_getter (found : h.objects o = some (pair false flag))
    (entry : Pop r h fn) (fresh : h.objects err = none)
    (path : Path h k (some fn) s t) (ok : Live P h) (mem : P t)
    (ledger : Tracked P seen h) :
    let i := getterEvent r h t o err k flag
    realized r dispatch i ∧ Checked P dispatch seen i ∧
    (pair false flag).base.own (key "1") ≠ none ∧
    ∃ u, i.after.objects o = some u ∧ u.base.own (key "1") = none ∧
      u.base.own lengthKey = some (lengthProp 2 false) := by
  intro i
  have run : Runs dispatch h (invoke t (.get k (.object o)))
      (failed r h o err flag) (.error (.thrown (.object err))) :=
    (get (ecma r {} {} none) path).mpr (rejected found entry fresh [])
  obtain ⟨u,present,_⟩ := ok _ mem
  have actual : realized r dispatch i :=
    ⟨⟨rfl,⟨u,present,rfl⟩,Runs.expose_thrown _ run⟩,True.intro⟩
  have ne : o ≠ err := by rintro rfl; rw [found] at fresh; contradiction
  exact ⟨actual,checked (ecma r {} {} none) actual
    ⟨mem,_,_,path,pop_callback found entry⟩ ok ledger,
    (fun h => by cases h),deleted false flag,
    (Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),rfl,rfl⟩


end Ecma262.Runtime.InvariantAudit.Accessors

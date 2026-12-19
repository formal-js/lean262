module

public import Ecma262.Runtime.AsyncFromSyncAudit.Next

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open PromiseAudit PromiseAudit.States
open RealmStages (Clear)
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {h f : Heap} {r caller : Realm} {g fn obj src identity : ObjectId}
    {opts : ScriptSyntax.Options} {i j k : Nat} {v : Value} {reject : Bool}

/-- The job posted for a settled value promise when done is false. -/
def job (r : Realm) (k : Nat) (reject : Bool) (v : Value) : ScheduledPromiseJob :=
  ⟨reaction (capAt k) reject (if reject then ⟨k+5⟩ else ⟨k+4⟩) v,some r,none⟩

def working (r : Realm) (h : Heap) : Heap :=
  {h with contexts := [{realm := r}],promiseJobs := []}

structure Launch (r : Realm) (f : Heap) (k j : Nat) (obj identity src : ObjectId)
    (reject : Bool) (v : Value) : Prop where
  idle : f.contexts = []
  queue : f.promiseJobs = [job r k reject v]
  yes : Code r (working r f) ⟨k+4⟩ (.promiseClosure (.unwrap false))
  no : Code r (working r f) ⟨k+5⟩ (.promiseClosure (.closeIterator (source obj identity)))
  pending : Cap r (working r f) (capAt k) ⟨j+1⟩
  parent : (working r f).objects r.objectProto = some bare
  result : (working r f).objects obj = some (hasDone r (.object src) false)
  space : (working r f).objects ⟨k+6⟩ = none

/-- A full execution with both handlers. The method returns a pending
promise even when the source value is an already-settled Promise. -/
theorem launch (method : Code r h fn (.asyncIterator .next))
    (live : h.objects g = some (wrapper r (source obj identity)))
    (getResult : Code r h identity (.asyncIterator .identity))
    (result : h.objects obj = some (hasDone r (.object src) false))
    (cell : h.objects src = some (plain r (outcome reject v))) (parent : h.objects r.objectProto = some bare)
    (proto : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (idle : h.contexts = []) (quiet : h.promiseJobs = []) (args : List Value) :
    ∃ f, Runs (ecmaDispatch caller opts) h (call (.object fn) (.object g) args)
        f (.ok (.object ⟨k+1⟩)) ∧ Launch r f k j obj identity src reject v := by
  let start := finish r (entered r fn h) k j
  let yes : ObjectId := ⟨k+4⟩
  let no : ObjectId := ⟨k+5⟩
  let one := PromiseAudit.close start r yes (.unwrap false) 1
  let both := PromiseAudit.close one r no (.closeIterator (source obj identity)) 1
  let last := afterNext r h fn obj identity src k j (outcome reject v) false
  let begin := working r last
  obtain ⟨ext,ready,room,_,jobs⟩ := prepare proto clear free fn
  have fresh : start.objects yes = none := room _ (Nat.le_refl _)
  have vac : one.objects no = none :=
    (unchanged _ _ _ _ _ (by simp [no,yes])).trans (room _ (Nat.le_succ _))
  have oneMore : Extends start one := Extends.closure fresh _ _ _
  have two : Extends one both := Extends.closure vac _ _ _
  have extra : Extends start both := oneMore.trans two
  have preserved := ext.trans extra
  have installed := preserved.1 _ _ cell
  have read (o : ObjectId) (diff : o ≠ src) : begin.objects o = both.objects o := by
    cases reject <;> exact Heap.get_other _ _ _ _ diff
  have old : Cap r both (capAt k) ⟨j+1⟩ := ready.keep extra
  have separate : (capAt k).promise ≠ src := (ContainerIterators.decidedFresh
    (clear ⟨k+1⟩ (show k ≤ k+1 by omega)) cell).symm
  have code {op : Builtin} {o : ObjectId} (ok : Code r both o op) : Code r begin o op :=
    preserve ok (read _ (away ok installed))
  have pair : Cap r begin (capAt k) ⟨j+1⟩ := by
    refine ⟨(read _ separate).trans old.pending,⟨code old.pair.resolve,code old.pair.reject⟩,?_⟩
    cases reject <;> exact old.openPair
  have apart : r.objectProto ≠ src := by
    intro eq;rw [eq,cell] at parent;cases parent
  have distinct : obj ≠ src := by
    intro eq;rw [eq,cell] at result;cases result
  have slot : start.objects ⟨k+6⟩ = none := room _ (show k+4 ≤ k+6 by omega)
  have spare : begin.objects ⟨k+6⟩ = none := by
    rw [read _ (ContainerIterators.decidedFresh slot (ext.1 _ _ cell)).symm]
    exact (unchanged _ _ no _ _ (by simp [no])).trans
      ((unchanged _ _ yes _ _ (by simp [yes])).trans slot)
  have onYes : Code r one yes (.promiseClosure (.unwrap false)) :=
    (closure_entry (closed start r yes (.unwrap false) 1)).code
  have onNo : Code r both no (.promiseClosure (.closeIterator (source obj identity))) :=
    (closure_entry (closed one r no (.closeIterator (source obj identity)) 1)).code
  refine ⟨last,public_next method live getResult result cell proto clear free args,
    idle,?_,code (two.thenCode onYes),code onNo,pair,(read _ apart).trans (preserved.1 _ _ parent),
    (read _ distinct).trans (preserved.1 _ _ result),spare⟩
  have origin : getActiveScriptOrModule both.contexts = none := by
    change getActiveScriptOrModule (context r fn :: h.contexts) = none
    rw [idle];rfl
  have queue : both.promiseJobs = [] := jobs.trans quiet
  cases reject
  · change both.promiseJobs ++ [⟨reaction (capAt k) false yes v,some r,
      getActiveScriptOrModule both.contexts⟩] = _
    rw [queue,origin];rfl
  · change both.promiseJobs ++ [⟨reaction (capAt k) true no v,some r,
      getActiveScriptOrModule both.contexts⟩] = _
    rw [queue,origin];rfl

theorem cleanup_missing (seen : h.objects obj = some (hasDone r (.object src) false))
    (parent : h.objects r.objectProto = some bare) (identity : ObjectId) :
    Runs (ecmaDispatch caller opts) h (cleanup r (source obj identity)) h (.ok none) := by
  let key' := key "return"
  have missing : Runs (ecmaDispatch caller opts) h (get obj key') h (.ok .undefined) := by
    refine .step (.invoke seen (body := ordinaryGet obj key' (.object obj)) rfl ?_) .done
    refine .step (.invoke seen (body := .done none) rfl .done) ?_
    refine .step (.invoke seen (body := .done (some r.objectProto)) rfl .done) ?_
    refine .step (.invoke parent (body := ordinaryGet r.objectProto key' (.object obj)) rfl ?_) .done
    refine .step (.invoke parent (body := .done none) rfl .done) ?_
    exact .step (.invoke parent (body := .done none) rfl .done) .done
  have get : Runs (ecmaDispatch caller opts) h (getMethod r (.object obj) key') h (.ok none) := by
    unfold getMethod
    exact Runs.bind_normal (p := getV r (.object obj) key') missing .done
  unfold cleanup
  exact Runs.bind_normal get .done

end Ecma262.Runtime.AsyncFromSyncAudit

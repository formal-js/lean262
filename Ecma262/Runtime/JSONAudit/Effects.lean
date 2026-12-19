module

public import Ecma262.Runtime.JSONAudit.Stringify
public import Ecma262.Runtime.ReflectAuditOrder

@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}

open ReflectAudit (plain lock own_locked)
open ReflectAudit.Order (Pop mark pop_call)

def hooked (pop : ObjectId) :=
  (Ordinary.create none).put (key "toJSON") ⟨.data (.object pop) true,true,true⟩

theorem pop_as_toJSON (method : Pop r h pop)
    (obj : h.objects o = some (plain (hooked pop))) :
    Runs (ecmaDispatch r) h (Effects.applyToJSON r JSString.empty (.object o))
      (h.set o (mark (hooked pop))) (.ok .undefined) := by
  have data : (plain (hooked pop)).base.own (key "toJSON") =
      some ⟨.data (.object pop) true,true,true⟩ := by simp [plain,hooked,Ordinary.put]
  have get := StandardConstructors.Generic.readOwn (caller := r) (host := {}) (opts := {})
    (policy := none) obj rfl rfl data
  obtain ⟨cell,live,_,_,yes,_⟩ := method.live
  have test : Runs (ecmaDispatch r) h (isCallable (.object pop)) h (.ok true) := by
    refine .step (.read live) ?_
    simp only [Program.bind,yes]
    exact .done
  apply Runs.bind_normal get
  apply Runs.bind_normal test
  exact pop_call method obj rfl rfl (by
    simp [hooked,lengthKey,Ordinary.put,Ordinary.create]
    decide +kernel) _

/-- Array.prototype.pop as toJSON writes length on its receiver, then
returns undefined. JSON.isRawJSON as the replacer turns this into false.
Omitting either call or reversing them gives a different observable result. -/
theorem Installed.toJSON_first (installed : Installed r h)
    (entry : Link r h .isRawJSON fn) (method : Pop r h pop)
    (obj : h.objects o = some (plain (hooked pop))) (fresh : h.objects root = none) :
    let next := (afterWrap h r root (.object o)).set o (mark (hooked pop))
    Public (ecmaDispatch r) r h .stringify [.object o,.object fn]
      next (.ok (.string (lit "false"))) ∧
    StandardObjects.own next o lengthKey = some ⟨.data (.number .zero) true,true,true⟩ := by
  intro next
  have ne : o ≠ root := by rintro rfl; rw [fresh] at obj; contradiction
  have diff : fn ≠ o := by
    rintro rfl
    obtain ⟨_,found,_,_,yes,_⟩ := entry.2.live
    rw [obj] at found
    cases found
    contradiction
  have dist := entry.2.fresh_ne fresh
  have distinct := WeakConstructors.Entry.fresh_ne method fresh
  refine ⟨installed.ok ?_ rfl,?_⟩
  · intro active
    let start := enter h r active
    let current := afterWrap start r root (.object o)
    have atCall : Link r start .isRawJSON fn := ⟨entry.1,entry.2.after rfl⟩
    have stillPop : Pop r current pop := WeakConstructors.Entry.after method (by
      simp only [current,afterWrap,Heap.get_other _ _ _ _ distinct]
      rfl)
    have stillHere : current.objects o = some (plain (hooked pop)) := by
      simp only [current,afterWrap,Heap.get_other _ _ _ _ ne]
      exact obj
    apply falseReplacer atCall fresh (pop_as_toJSON stillPop stillHere)
    change (current.set o (mark (hooked pop))).objects fn = start.objects fn
    simp only [current,afterWrap,Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ dist]
  · simp only [StandardObjects.own,next,Heap.get_set,Option.bind_some]
    exact ReflectAudit.Order.mark_at _

open JSON.Revive

/-- For an entry modified by a preceding callback, even a new primitive
has a context object but no own source. The fresh Get controls the visit. -/
theorem changed {δ : Dispatch} (read : Runs δ h (get o (.str k)) mid (.ok value))
    (fresh : mid.objects context = none) (simple : value.kind ≠ .object)
    (old : ParseRecord) (different : old.value ≠ value) :
    Runs δ h (visit r o k (some old)) (mid.set context (empty r))
      (.ok (.walk ⟨o,k,value,context⟩ .leaf)) ∧
    StandardObjects.own (mid.set context (empty r)) context (key "source") = none := by
  refine ⟨?_,by rw [StandardObjects.own,Heap.get_set]; rfl⟩
  apply Runs.bind_normal read
  have make : Runs δ mid (ordinaryObjectCreate (some r.objectProto))
      (mid.set context (empty r)) (.ok context) := .step (.alloc fresh) .done
  apply Runs.bind_normal make
  rw [Records.changed old value different]
  cases value <;> first | contradiction | exact .done

theorem applied {δ : Dispatch} (v : Value)
    (result : Runs δ h (if v = .undefined then invoke o (.delete (.str k))
      else createDataProperty o (.str k) v) final out) :
    Runs δ h (applyResult o k v) final (out.map (fun _ => ())) := by
  by_cases yes : v = .undefined
  all_goals simp only [applyResult,yes,ite_true,ite_false] at result ⊢
  all_goals cases out <;> first | exact .bind_normal result .done | exact .bind_abrupt result

theorem locked (found : h.objects o = some (lock (.str name) value)) (replacement : Value) :
    Runs (ecmaDispatch r) h (applyResult o name replacement) h (.ok ()) := by
  have action : Runs (ecmaDispatch r) h
      (if replacement = .undefined then invoke o (.delete (.str name))
       else createDataProperty o (.str name) replacement) h (.ok false) := by
    split
    · refine .step (.invoke found (body := saveChange o (lock (.str name) value)
        ((lock (.str name) value).base.delete (.str name))) rfl ?_) .done
      rw [Ordinary.delete,own_locked]
      exact .done
    · refine .step (.invoke found (body := saveChange o (lock (.str name) value)
        ((lock (.str name) value).base.defineOwnProperty (.str name) (dataDescriptor replacement))) rfl ?_) .done
      rw [Ordinary.defineOwnProperty,own_locked]
      exact .done
  exact applied replacement action

end Ecma262.Runtime.JSONAudit

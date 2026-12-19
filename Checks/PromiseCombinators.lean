import Ecma262.Runtime.PromiseCombinators

namespace Checks.PromiseCombinators
open Ecma262 Ecma262.Runtime Ecma262.Runtime.PromiseCombinators

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {r : Realm} {cap : PromiseCapability}
  {ctor resolve obj : ObjectId} {it : IteratorRecord} {results called : RecordId}
  {v answer : Value} {kind : Combinator} {index : Nat} {reject : Bool}

def put (h : Heap) (id : RecordId) (p : PromiseRecord) :=
  {h with promiseRecords := fun i => if i = id then some p else h.promiseRecords i}

theorem invalid_constructor (iterable : Value) :
    promiseCombine r kind .null iterable = .raise .typeError := rfl

theorem missing_resolve (lookup : Runs δ h (get ctor (key "resolve")) h₁ (.ok .undefined)) :
    Runs δ h (getPromiseResolve ctor) h₁ (.error (.fault .typeError)) := by
  apply Runs.bind_normal lookup
  exact .done

/-- This covers switching from the fulfilled callback to the rejected
callback of the same allSettled element, even after the count reached 0. -/
theorem duplicate_element (used : h.promiseRecords called = some (.called true)) :
    Runs δ h (promiseElement r kind cap results called index reject v) h (.ok .undefined) :=
  .step (.readRecord used) .done

theorem all_before_exhaustion (n : Nat) (xs : List Value)
    (unused : h.promiseRecords called = some (.called false))
    (data : h.promiseRecords results = some (.results xs (n+2)))
    (bound : index < xs.length) :
    Runs δ h (promiseElement r .all cap results called index false v)
      (put (put h called (.called true)) results (.results (xs.set index v) (n+1)))
      (.ok .undefined) := by
  have different : results ≠ called := by rintro rfl; simp [data] at unused
  have saved : (put h called (.called true)).promiseRecords results =
      some (.results xs (n+2)) := by simp [put,different,data]
  refine .step (.readRecord unused) (.step (.writeRecord unused) (.step (.readRecord saved) ?_))
  simp only [Program.bind,bound,↓reduceIte]
  exact .step (.writeRecord saved) .done

theorem last_any_rejection (xs : List Value)
    (unused : h.promiseRecords called = some (.called false))
    (data : h.promiseRecords results = some (.results xs 1))
    (bound : index < xs.length)
    (last : Runs δ (put (put h called (.called true)) results (.results (xs.set index v) 0))
      (settle r .any cap (xs.set index v)) h₁ outcome) :
    Runs δ h (promiseElement r .any cap results called index true v) h₁ outcome := by
  have different : results ≠ called := by rintro rfl; simp [data] at unused
  have saved : (put h called (.called true)).promiseRecords results =
      some (.results xs 1) := by simp [put,different,data]
  refine .step (.readRecord unused) (.step (.writeRecord unused) (.step (.readRecord saved) ?_))
  simp only [Program.bind,bound,↓reduceIte]
  exact .step (.writeRecord saved) last

theorem allSettled_rejection (fresh : h.objects obj = none)
    (status : Executes δ (h.set obj {base := Ordinary.create (some r.objectProto)})
      (.invoke obj (.defineOwn (key "status") (dataDescriptor (.string (lit "rejected")))))
      h₁ (.ok true))
    (reason : Executes δ h₁ (.invoke obj (.defineOwn (key "reason") (dataDescriptor v)))
      h₂ (.ok true)) :
    Runs δ h (snapshot r true v) h₂ (.ok (.object obj)) :=
  .step (.alloc fresh) (.step status (.step reason .done))

theorem aggregate_error (xs : List Value) (arr : ObjectId) (fresh : h.objects obj = none)
    (array : Runs δ (h.set obj (errorCell (r.errorProto .aggregate)))
      (createArrayFromList r xs) h₁ (.ok arr))
    (install : Executes δ h₁ (.invoke obj
      (.defineOwn (key "errors") (dataDescriptor (.object arr) false))) h₂ (.ok true))
    (rejected : Runs δ h₂ (call (.object cap.reject) .undefined [.object obj]) h₃ outcome) :
    Runs δ h (settle r .any cap xs) h₃ outcome := by
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal array
  exact .step install rejected

theorem empty_race (done : Runs δ h (it.stepValue r) h₁ (.ok (it.finish,.ok none))) :
    Runs δ h (performPromiseRace r it ctor cap resolve) h₁
      (.ok (it.finish,.ok (.object cap.promise))) := by
  refine .loop (.stop ?_) .done
  apply Runs.bind_normal done
  exact .done

theorem failed_step (failed : Runs δ h (it.stepValue r) h₁ (.ok (it.finish,.error e))) :
    Runs δ h (performPromiseRace r it ctor cap resolve) h₁
      (.ok (it.finish,.error e)) := by
  refine .loop (.stop ?_) .done
  apply Runs.bind_normal failed
  exact .done

theorem failed_subscription (elem : Runs δ h (it.stepValue r) h₁ (.ok (it,.ok (some v))))
    (failed : Runs δ h₁ (call (.object resolve) (.object ctor) [v]) h₂ (.error e)) :
    Runs δ h (performPromiseRace r it ctor cap resolve) h₂ (.ok (it,.error e)) := by
  refine .loop (.stop ?_) .done
  apply Runs.bind_normal elem
  apply Runs.bind_normal (Runs.bind_abrupt failed).capture
  exact .done

theorem done_skips_close
    (rejected : Runs δ h (call (.object cap.reject) .undefined [v]) h₁ (.ok answer)) :
    Runs δ h (finishPromiseCombination r cap (it.finish,.error (.thrown v)))
      h₁ (.ok (.object cap.promise)) := by
  apply Runs.bind_normal rejected
  exact .done

theorem abrupt_closes_before_reject (openIt : it.done = false)
    (closed : Runs δ h (it.close r (.error (.thrown v) : Outcome Value))
      h₁ (.error (.thrown v)))
    (rejected : Runs δ h₁ (call (.object cap.reject) .undefined [v]) h₂ (.ok answer)) :
    Runs δ h (finishPromiseCombination r cap (it,.error (.thrown v)))
      h₂ (.ok (.object cap.promise)) := by
  simp only [finishPromiseCombination,openIt,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal closed.capture
  apply Runs.bind_normal rejected
  exact .done

theorem shared_guard (f g : ObjectId) (fresh : h.promiseRecords called = none)
    (first : Runs δ (put h called (.called false))
      (createPromiseClosure r (.element .allSettled cap results called index false) 1)
      h₁ (.ok f))
    (second : Runs δ h₁
      (createPromiseClosure r (.element .allSettled cap results called index true) 1)
      h₂ (.ok g)) :
    Runs δ h (callbacks r .allSettled cap results index) h₂ (.ok (f,g)) := by
  refine .step (.newRecord fresh) ?_
  apply Runs.bind_normal first
  apply Runs.bind_normal second
  exact .done

/-- In particular, `after` may already contain answers that `before`
did not, and the live count may have decreased during the resolve call. -/
theorem reentrant_resolve (before after : List Value) (original live : Nat)
    (next : Value) (f g : ObjectId)
    (start : h.promiseRecords results = some (.results before original))
    (resolved : Runs δ (put h results (.results (before ++ [.undefined]) original))
      (call (.object resolve) (.object ctor) [v]) h₁ (.ok next))
    (made : Runs δ h₁ (callbacks r kind cap results index) h₂ (.ok (f,g)))
    (now : h₂.promiseRecords results = some (.results after live))
    (subscription : Runs δ (put h₂ results (.results after (live+1)))
      (invokeValue r next (key "then") [.object f,.object g]) h₃ (.ok answer)) :
    Runs δ h (subscribe r kind ctor cap resolve results index v) h₃ (.ok (index+1)) := by
  refine .step (.readRecord start) (.step (.writeRecord start) ?_)
  apply Runs.bind_normal resolved
  apply Runs.bind_normal made
  refine .step (.readRecord now) (.step (.writeRecord now) ?_)
  apply Runs.bind_normal subscription
  exact .done

theorem empty_any (fresh : h.promiseRecords results = none)
    (done : Runs δ (put h results (.results [] 1))
      (it.stepValue r) h₁ (.ok (it.finish,.ok none)))
    (pending : h₁.promiseRecords results = some (.results [] 1))
    (rejected : Runs δ (put h₁ results (.results [] 0)) (settle r .any cap []) h₂ (.ok answer)) :
    Runs δ h (performPromiseAny r it ctor cap resolve)
      h₂ (.ok (it.finish,.ok (.object cap.promise))) := by
  refine .step (.newRecord fresh) (.loop (.stop ?_) .done)
  apply Runs.bind_normal done
  apply Runs.bind_normal (Runs.capture (result := .ok (.object cap.promise)) ?_)
  · exact .done
  refine .step (.readRecord pending) (.step (.writeRecord pending) ?_)
  apply Runs.bind_normal rejected
  exact .done

end Checks.PromiseCombinators

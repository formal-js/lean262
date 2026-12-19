import Ecma262.Runtime.ModuleExamples

namespace Checks.ModuleExamples

open Ecma262 Ecma262.Runtime Ecma262.Runtime.ModuleExamples

set_option maxRecDepth 8192

theorem source_suite {r : Realm}
    (checked : (checkAll r parseBudget fuel jobLimit).isOk = true) :
    ∀ x, Trace x r := by
  cases h : checkAll r parseBudget fuel jobLimit with
  | error => rw [h] at checked; contradiction
  | ok proof => exact proof.down

theorem rows_of_snapshot {h : Heap} {n : Nat} {p : ObjectId} {x : Snapshot}
    (seen : snapshot h n p = some x) : rows h n = some x.fields := by
  unfold snapshot at seen
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at seen
  obtain ⟨_,_,_,_,_,_,fields,read,_,_,rfl⟩ := seen
  exact read

/-- All three figures with resolvable edges end loading unlinked. The
missing import instead yields a rejected promise and leaves A new. -/
theorem unresolved (r : Realm) (run : Trace .missing r) :
    ∃ before last p reason,
      Runs (Example.missing.dispatch r) before (loadRequestedModules r a) last (.ok p) ∧
      settlement last p = some (.rejected reason) ∧
      rows last 1 = some [{ancestor := none, status := .new}] := by
  cases run with
  | missing _ _ _ loaded rejection unchanged => exact ⟨_,_,_,_,loaded,rejection,unchanged⟩
  | syntaxError bad => contradiction
  | evaluated _ loaded => cases loaded.figure

/-- Kernel derivations, independent of the concrete host used for the
executable source suite. The back edge adds no second A to the list
of visited module records. -/
theorem visited_once (r : Realm) (cycle : Bool) :
    ∃ h, Runs (Imports.dispatch r cycle) (Imports.initialHeap r cycle) (Imports.load r) h (.ok ()) ∧
      (h.loadingStates 0).map (·.visited) = some [a,b,c] ∧
      rows h 3 = some (initial 3 .unlinked) ∧
      edges h 3 = some (Imports.figure cycle).edges := by
  obtain ⟨h,run,seen⟩ := Imports.loaded r cycle
  exact ⟨h,run,congrArg Imports.Observations.visited seen,
    congrArg Imports.Observations.loaded seen,congrArg Imports.Observations.edges seen⟩

theorem cycle_roots (r : Realm) :
    let δ := Imports.dispatch r true
    ∃ h h' final,
      Runs δ (Imports.initialHeap r true) (Imports.load r) h (.ok ()) ∧
      Runs δ h (linkModule a) h' (.ok ()) ∧
      Runs δ h' (Imports.evaluateGraph r) final (.ok ([],.ok 3)) ∧
      (rows final 3).map (List.map Row.status) = some [.evaluated,.evaluated,.evaluated] ∧
      (rows final 3).map (List.map Row.root) = some [some a,some a,some c] := by
  obtain ⟨_,loaded,_,linked,_,evaluated,seen⟩ := Imports.course r
  exact ⟨_,_,_,loaded,linked,evaluated,congrArg (Option.map (List.map Row.status)) seen,
    congrArg (Option.map (List.map Row.root)) seen⟩

theorem retry (x : Example) (r : Realm) (bad : x = .badImport ∨ x = .badCycleImport)
    (run : Trace x r) :
    ∃ h h' h'',
      Runs (x.dispatch r) h (linkModule a) h' (.error (.fault .syntaxError)) ∧
      Runs (x.dispatch r) h' (linkModule a) h'' (.error (.fault .syntaxError)) ∧
      (rows h' 3).map (List.map Row.status) = some [.unlinked,.unlinked,.linked] ∧
      rows h'' 3 = rows h' 3 := by
  cases run with
  | missing none => rcases bad with rfl|rfl <;> contradiction
  | evaluated good => rcases bad with rfl|rfl <;> contradiction
  | syntaxError _ loaded failed rollback retry same =>
    refine ⟨_,_,_,failed,retry,?_⟩
    have figure := loaded.figure
    rcases bad with rfl|rfl <;> cases figure <;>
      exact ⟨congrArg (Option.map (List.map Row.status)) rollback,same.trans rollback.symm⟩

theorem remembers_exception (x : Example) (r : Realm) (bad : x = .throwB ∨ x = .throwA)
    (run : Trace x r) :
    ∃ last final pa pb,
      (rows last 3).map (List.map Row.error) = some [some .null,some .null,none] ∧
      Runs (x.dispatch r) last (reuse r) final (.ok (pa,pb)) ∧
      settlement final pa = some (.rejected .null) ∧
      settlement final pb = some (.rejected .null) ∧
      rows final 3 = rows last 3 := by
  cases run with
  | missing none => rcases bad with rfl|rfl <;> contradiction
  | syntaxError badLink => rcases bad with rfl|rfl <;> contradiction
  | evaluated _ _ _ _ _ jobs again original same expected unchanged =>
    have seen := jobs.last
    refine ⟨_,_,_,_,?_,again,?_⟩
    · rcases bad with rfl|rfl
      · exact congrArg (Option.map (List.map Row.error))
          (rows_of_snapshot (x := syncEnd false true) seen)
      · exact congrArg (Option.map (List.map Row.error))
          (rows_of_snapshot (x := syncEnd true true) seen)
    · rcases bad with rfl|rfl <;> cases expected <;> exact ⟨original,same,unchanged⟩

theorem order_of_fulfillments (r : Realm) (trace : Trace .asynchronous r) :
    ∃ h last p,
      History (Example.asynchronous.dispatch r) r p 5 h
        [Async.launched,Async.afterE,Async.afterD,Async.afterC,Async.afterB,Async.afterA] last ∧
      snapshot h 5 p = some Async.launched ∧ snapshot last 5 p = some Async.afterA ∧
      last.promiseJobs = [] := by
  cases trace with
  | missing none => contradiction
  | syntaxError bad => contradiction
  | evaluated _ _ _ _ _ jobs =>
    obtain ⟨_,allJobs⟩ := jobs.drained
    exact ⟨_,_,_,jobs,jobs.first,jobs.last,allJobs.ends.2⟩

theorem rejection_sequence (r : Realm) (trace : Trace .rejectC r) :
    ∃ h last p,
      History (Example.rejectC.dispatch r) r p 5 h
        [Async.launched,Async.afterE,Async.afterD,Async.rejected false,Async.rejected true] last ∧
      snapshot last 5 p = some (Async.rejected true) := by
  cases trace with
  | missing none => contradiction
  | syntaxError bad => contradiction
  | evaluated _ _ _ _ _ jobs => exact ⟨_,_,_,jobs,jobs.last⟩

theorem error_cannot_be_hidden (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :
    let start := Async.beforeRejection r base ms
    ∃ mid last,
      Runs (ecmaDispatch r) start (asyncModuleExecutionRejected c .null) mid (.ok ()) ∧
      Runs (ecmaDispatch r) mid (Async.fulfill r b) last (.ok ()) ∧
      ((snapshot last 5 Async.top.promise).map (·.fields.head?)) =
        some (some ⟨some 0,.evaluated,.done,[],some 2,some .null,some a⟩) ∧
      snapshot last 5 Async.top.promise ≠ some
        {Async.rejected true with fields := [Async.table9A,Async.table9B,
          Async.finished Async.readyC (some .null),Async.finished Async.startD,
          Async.finished Async.startE]} := by
  obtain ⟨mid,last,failed,_,completed,final⟩ := Async.rejects_then_finishes r base ms
  refine ⟨mid,last,failed,completed,?_⟩
  rw [final]
  exact ⟨rfl,by decide⟩

end Checks.ModuleExamples

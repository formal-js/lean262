module

public import Ecma262.Runtime.IteratorWindowAudit.Creation

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
open LazyFn (Yield)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {q : Count}
    {h z : Heap} {v : Value} {out : Outcome Yield}

/-- ReturnCompletion(undefined) completes the helper with no yielded value
on normal cleanup. A failed return or non-object result supersedes it. -/
def finish (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect Yield :=
  fun h z out => ∃ reply, Runs δ h (ZipAudit.closing r it) z reply ∧
    out = match reply with
    | .error err => .error err
    | .ok none | .ok (some (.object _)) => .ok none
    | .ok (some _) => .error (.fault .typeError)

theorem run_finish : run δ (it.close r (.ok (none : Yield))) = finish δ r it := by
  funext h z out
  apply propext
  change Runs δ h (Program.bind (ZipAudit.closing r it).capture fun reply =>
    Program.endWith (IteratorRecord.closeDecision (.ok none) reply)) z out ↔ _
  rw [ZipAudit.inspect_iff]
  simp only [EnvironmentRecords.finish_iff,finish]
  constructor
  · rintro ⟨_,ans,run,rfl,rfl⟩
    refine ⟨_,run,?_⟩
    rcases ans with err|(_|v) <;> first | rfl | cases v <;> rfl
  · rintro ⟨ans,run,rfl⟩
    refine ⟨_,_,run,rfl,?_⟩
    rcases ans with err|(_|v) <;> first | rfl | cases v <;> rfl

def take (δ : Dispatch) (r : Realm) (it : IteratorRecord) (q : Count) : Effect Yield :=
  if q = .finite 0 then finish δ r it
  else followed (stepValue δ r it) fun
  | none => success none
  | some v => success (some (v,.take it q.pred.number))

theorem run_take (valid : q.safe) : run δ (lazyStep r (.take it q.number)) = take δ r it q := by
  simp only [lazyStep,LazyFn.take,take]
  by_cases eq : q = .finite 0
  · rw [ite_eq_left ((Count.zero valid).mpr eq),ite_eq_left eq]
    exact run_finish
  rw [ite_eq_right (mt (Count.zero valid).mp eq),ite_eq_right eq,Count.dec valid eq]
  simp only [Bind.bind,run_bind,ArgumentAudit.run_take]
  congr 1; funext got
  cases got <;> exact run_done _

theorem take_one (ran : stepValue δ r it h z (.ok (some v))) :
    Runs δ h (lazyStep r (.take it .one)) z (.ok (some (v,.take it .zero))) := by
  have one : Count.number (.finite 1) = .one := by decide +kernel
  have zero : (Count.pred (.finite 1)).number = .zero := by decide +kernel
  change run δ _ _ _ _
  rw [← one,run_take (by exact (by decide : 1 < 2^53)),take,ite_eq_right (by decide)]
  exact .inl ⟨_,_,ran,rfl,by rw [zero]⟩

end Ecma262.Runtime.IteratorWindowAudit

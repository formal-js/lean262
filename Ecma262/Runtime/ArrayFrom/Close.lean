module

public import Ecma262.Runtime.ArrayFrom.Base

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArgumentAudit (inspect run_inspect)
open CollectionAbrupt (Published expose_error)

/-- The callback or property operation may throw an existing value or
report a fault needing a fresh error object. Both have to be visible to
the iterator's return getter. -/
def publish (r : Realm) (work : Effect α) : Effect α := fun h final out =>
  match out with
  | .ok v => work h final (.ok v)
  | .error e => ∃ m raw, work h m (.error raw) ∧ Published r m raw final e

theorem run_publish {work : Program α} : run δ (exposeThrow r work) = publish r (run δ work) := by
  funext h final out
  apply propext
  cases out
  · exact expose_error
  · exact BufferConstructors.exposed_ok

theorem publish_noFault {work : Effect α} :
    ¬publish r work h final (.error (.fault e)) := by
  rintro ⟨_,raw,_,pub⟩
  cases raw <;> simp [Published] at pub

def close (δ : Dispatch) (r : Realm) (it : IteratorRecord) (e : Abrupt) : Effect α :=
  fun h final out => ∃ reply,
    Runs δ h (ZipAudit.closing r it) final reply ∧
    out = IteratorRecord.closeDecision (.error e) reply

theorem run_close : run δ (it.close r (.error e : Outcome α)) = close δ r it e := by
  funext h final out
  apply propext
  change Runs δ h (Program.bind (ZipAudit.closing r it).capture fun reply =>
    Program.endWith (IteratorRecord.closeDecision (.error e) reply)) final out ↔ _
  rw [ZipAudit.inspect_iff]
  simp only [EnvironmentRecords.finish_iff]
  constructor
  · rintro ⟨_,ans,run,rfl,rfl⟩; exact ⟨_,run,rfl⟩
  · rintro ⟨ans,run,rfl⟩; exact ⟨_,_,run,rfl,rfl⟩

theorem close_throw {out : Outcome α} :
    close δ r it (.thrown v) h final out ↔
      (∃ reply, Runs δ h (ZipAudit.closing r it) final reply) ∧ out = .error (.thrown v) := by
  simp only [close,IteratorRecord.close_preserves_throw,exists_and_right]

theorem close_failed {out : Outcome α} (act : close δ r it e h final out) :
    ∃ reason, out = .error reason := by
  obtain ⟨reply,_,rfl⟩ := act
  rcases reply with a|(_|v) <;> cases e <;> first | exact ⟨_,rfl⟩ | cases v <;> exact ⟨_,rfl⟩

def guarded (δ : Dispatch) (r : Realm) (it : IteratorRecord) (work : Effect α) : Effect α :=
  inspect (publish r work) fun
    | .ok x => success x
    | .error e => close δ r it e

theorem run_guard {work : Program α} :
    run δ (it.onAbrupt r (exposeThrow r work)) = guarded δ r it (run δ work) := by
  simp only [IteratorRecord.onAbrupt,Bind.bind,run_inspect,run_publish,guarded]
  funext h final out
  apply propext
  unfold inspect
  refine exists_congr fun m => exists_congr fun result => and_congr_right fun first => ?_
  rcases result with (_|kind|_)|x
  case ok => simp only [pure,run_done]
  all_goals first | exact False.elim (publish_noFault first) | simp only [run_close]

theorem guarded_ok {work : Effect α} :
    guarded δ r it work h final (.ok x) ↔ work h final (.ok x) := by
  constructor
  · rintro ⟨_,e|y,act,rest⟩
    · obtain ⟨_,eq⟩ := close_failed (e := e) rest; contradiction
    · obtain ⟨rfl,eq⟩ := rest; cases eq; exact act
  · exact fun act => ⟨_,.ok x,act,rfl,rfl⟩

theorem guarded_error {work : Effect α} :
    guarded δ r it work h final (.error e) ↔
    ∃ failed raw prepared reason, work h failed (.error raw) ∧ Published r failed raw prepared reason ∧
      close δ r it reason prepared final (.error e : Outcome α) := by
  constructor
  · rintro ⟨_,reason|y,act,rest⟩
    · obtain ⟨_,_,body,pub⟩ := act
      exact ⟨_,_,_,_,body,pub,rest⟩
    · cases rest.2
  · rintro ⟨_,_,_,reason,body,pub,rest⟩
    exact ⟨_,.error reason,⟨_,_,body,pub⟩,rest⟩

end Ecma262.Runtime.ArrayFrom

module

public import Ecma262.Runtime.IteratorWindowAudit.Progress

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords
open IteratorConstructors (Installed Linked helper)
open IteratorTransformAudit (publicCall)
open WeakConstructors (enter)
open ZipAudit (Prepared closing)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {r initial : Realm} {op : Op} {recv v : Value} {args : List Value}
  {h z : Heap} {obj fn : ObjectId} {plan : Plan} {state next : LazyState} {it : IteratorRecord}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- On a public call, conversion effects happen in the builtin context.
A successful result has saved exactly one underlying iterator and starts
in suspendedStart. There has been no IteratorStep. -/
theorem created (live : Installed r h) (link : Linked r h op.member fn) :
    Runs dispatch h (publicCall r op.member (.object obj) args) z (.ok v) ↔
      ∃ mid ready plan next id, check dispatch r op obj args (enter h r fn) mid (.ok plan) ∧
        plan.valid ∧ method dispatch obj (.get (key "next") (.object obj)) mid ready (.ok next) ∧
        ready.objects id = none ∧
        let it : IteratorRecord := ⟨obj,next,false⟩
        let state := plan.start it
        Ready it state ∧ state.openIterators = [it] ∧
        z = {ready.set id (helper r ready (.lazy state)) with contexts := h.contexts} ∧
        v = .object id := by
  rw [IteratorTransformAudit.installed live link (op := op.tag) rfl run_prepare,
    ←run_lazy]
  change (∃ last, Runs dispatch (enter h r fn) (iteratorLazy r op.tag (.object obj) args)
    last (.ok v) ∧ z = {last with contexts := h.contexts}) ↔ _
  simp only [lazy_ok]
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,validation,valid,read,free,rfl,eq⟩,back⟩
    exact ⟨_,_,_,_,_,validation,valid,read,free,start_ready valid,open_start _ _,back,eq⟩
  · rintro ⟨_,_,_,_,_,validation,valid,read,free,_,_,back,eq⟩
    exact ⟨_,⟨_,_,_,_,_,validation,valid,read,free,rfl,eq⟩,back⟩

/-- A return at a full yield visits precisely the saved iterator, even if
the resulting take counter is now zero. After an undersized yield the
input has already reported done, so no return getter is evaluated. -/
theorem Ready.close (ready : Ready it state) {out : Outcome (Option (ObjectId × HelperState))} :
    Runs δ h (runHelperClosure r (.lazy state) true) z out ↔
      (state = .lastPartial ∧ z = h ∧ out = .ok none) ∨
      (state ≠ .lastPartial ∧ ∃ mid answer, Runs δ h (closing r it) mid answer ∧
        Prepared r mid (IteratorRecord.closeDecision (.ok none) answer) z out) := by
  change Runs δ h (iteratorCloseAll r state.openIterators (.ok none)) z out ↔ _
  rcases ready.openIterators with ⟨rfl,empty⟩|⟨ne,one⟩
  · simp only [empty,ne_eq,not_true_eq_false,false_and,or_false,true_and]
    exact EnvironmentRecords.finish_iff
  rw [one,ZipAudit.close_iff]
  simp only [List.reverse_singleton,ne,ne_eq,not_false_eq_true,false_and,false_or,true_and]
  constructor
  · rintro ⟨_,steps⟩
    cases steps with
    | cons prepare first rest =>
      obtain ⟨rfl,rfl⟩ := prepare
      cases rest with
      | nil last => exact ⟨_,_,first,last⟩
  · rintro ⟨_,_,first,last⟩
    exact ⟨_,.cons (q := .ok none) ⟨rfl,rfl⟩ first (.nil last)⟩

/-- The return guarantee applies after every successful pull from
a reachable state, regardless of the intervening heap effects. -/
theorem after_yield (arrays : TemplateAudit.Arrays δ) (ready : Ready it state)
    (ran : Runs δ h (lazyStep r state) z (.ok (some (v,next)))) {start final : Heap}
    {out : Outcome (Option (ObjectId × HelperState))} :
    Runs δ start (runHelperClosure r (.lazy next) true) final out ↔
      (next = .lastPartial ∧ final = start ∧ out = .ok none) ∨
      (next ≠ .lastPartial ∧ ∃ mid answer, Runs δ start (closing r it) mid answer ∧
        Prepared r mid (IteratorRecord.closeDecision (.ok none) answer) final out) :=
  (progress arrays ready ran).close

end Ecma262.Runtime.IteratorWindowAudit

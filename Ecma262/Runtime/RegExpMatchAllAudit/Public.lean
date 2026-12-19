module

public import Ecma262.Runtime.RegExpMatchAllAudit.Outcomes

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords PromiseAudit
open WeakConstructors (enter)
open Enumeration (publish hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 1480000
variable {r initial outer : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
    {h mid f z : Heap} {v recv : Value} {args : List Value}
    {obj fn : ObjectId} {c : Cell} {it : RegExpIterator} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem observed {op : RegExpMethod} {sem : Effect Value}
    (code : Code r h fn (.regExpMethod op))
    (meaning : run dispatch (regExpMethod r op recv (argument args 0) (argument args 1)) = sem) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  rw [code.call_iff]
  change Runs dispatch h (active r fn (regExpMethod r op recv (argument args 0) (argument args 1))) f out ↔ _
  rw [active,GlobalAudit.restored,←meaning]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,context,run]
    rfl
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,enter,context,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem matchAll_public (code : Code r h fn (.regExpMethod .matchAll)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (start dispatch r recv (argument args 0)) h f out :=
  observed code run_start

theorem next_public (code : Code r h fn (.regExpMethod .iteratorNext)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (next dispatch r recv) h f out :=
  observed code (run_next (fun _ _ _ _ _ => rfl))

/-- Transfer from the String method. Its guard and lookup may change
the heap before @@matchAll is reached, and the method may belong to a
different realm. The original string receiver is passed uncoerced. -/
theorem string_handoff
    (input : SubstitutionAudit.require recv h h (.ok ()))
    (guard : SubstitutionAudit.global dispatch outer obj h mid (.ok ()))
    (lookup : StringAudit.hook dispatch obj outer.matchAllSymbol mid z (.ok (some fn)))
    (code : Code r z fn (.regExpMethod .matchAll))
    (body : ArrayPublic.observe r fn (start dispatch r (.object obj) recv) z f out) :
    Runs dispatch h (stringPattern outer .matchAll recv (.object obj)) f out := by
  refine StringAudit.customPattern (fn := fn) (mid := mid) (start := z) input guard lookup ?_
  rw [←run_call]
  exact (matchAll_public code).mpr body

theorem next_ok (code : Code r h fn (.regExpMethod .iteratorNext))
    (found : h.objects obj = some c) (slot : c.regExpIterator = some it) :
    Runs dispatch h (call (.object fn) (.object obj) args) f (.ok v) ↔
      ∃ last, step dispatch r obj it (entered r fn h) last (.ok v) ∧
        f = {last with contexts := h.contexts} := by
  rw [next_public code,ArrayPublic.observe]
  have here : (enter h r fn).objects obj = some c := found
  simp only [next,object_at here,slot]
  rfl

theorem public_typeError {err : ObjectId}
    (code : Code r h fn (.regExpMethod .iteratorNext))
    (found : h.objects obj = some c) (missing : c.regExpIterator = none)
    (free : h.objects err = none) :
    Runs dispatch h (call (.object fn) (.object obj) args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  rw [code.call_iff]
  have here : (entered r fn h).objects obj = some c := found
  have fail : Runs dispatch (entered r fn h) (regExpIteratorNext r (.object obj))
      (entered r fn h) (.error (.fault .typeError)) := by
    rw [on_cell (fun _ _ _ _ _ => rfl) here,missing]
    exact ⟨rfl,rfl⟩
  exact withContext_restores _ _ (Heap.set (entered r fn h) err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _ (fail.expose_fault r free)

end Ecma262.Runtime.RegExpMatchAllAudit

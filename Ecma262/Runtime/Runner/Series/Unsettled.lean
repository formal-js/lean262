module

public import Ecma262.Runtime.Runner.Series.ScriptJobs

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Rejections

/-- The rejection tracker may observe a handle much later, after
notifications for other Promises. Keep identities until then. -/
def consume (active : List ObjectId) : Events → Option (List ObjectId)
  | [] => some active
  | (o,false) :: rest => if o ∈ active then none else consume (o :: active) rest
  | (o,true) :: rest => if o ∈ active then consume (active.erase o) rest else none

variable {active remaining : List ObjectId} {events : Events} {o : ObjectId}

theorem consume_append (active : List ObjectId) (left right : Events) :
    consume active (left ++ right) =
      (consume active left).bind (fun current => consume current right) := by
  induction left generalizing active with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨obj,_|_⟩ := hd <;> by_cases mem : obj ∈ active <;> simp [consume,mem,ih]

theorem empty_iff : consume active events = some [] ↔ Balanced active events := by
  rw [← check_iff]
  induction events generalizing active with
  | nil => simp [consume,check]
  | cons hd rest ih =>
    obtain ⟨obj,_|_⟩ := hd <;> by_cases mem : obj ∈ active <;> simp [consume,check,mem,ih]

/-- A rejection is outstanding exactly when no matching handle
has been observed since that event. -/
def unmatched (o : ObjectId) (events : Events) : Prop :=
  ∃ before after, events = before ++ (o,false) :: after ∧ (o,true) ∉ after

theorem last_active (unique : active.Nodup) (ok : consume active events = some remaining) :
    o ∈ remaining ↔ (o ∈ active ∧ (o,true) ∉ events) ∨ unmatched o events := by
  induction events generalizing active with
  | nil =>
    simp only [consume,Option.some.injEq] at ok
    simp [unmatched,ok]
  | cons hd rest ih =>
    obtain ⟨obj,flag⟩ := hd
    have decomp : unmatched o ((obj,flag) :: rest) ↔
        ((obj,flag) = (o,false) ∧ (o,true) ∉ rest) ∨ unmatched o rest := by
      constructor
      · rintro ⟨_|⟨head,tail⟩,after,eq,none⟩
        · exact .inl ⟨(List.cons.inj eq).1,by rwa [(List.cons.inj eq).2]⟩
        · exact .inr ⟨tail,after,(List.cons.inj eq).2,none⟩
      · rintro (⟨eq,none⟩ | ⟨before,after,rfl,none⟩)
        · exact ⟨[],rest,by rw [eq]; rfl,none⟩
        · exact ⟨_ :: before,after,rfl,none⟩
    rw [decomp]
    cases flag
    · rw [consume] at ok
      split at ok
      · contradiction
      rw [ih (List.nodup_cons.mpr ⟨by assumption,unique⟩) ok]
      simp only [List.mem_cons,Prod.mk.injEq]
      grind
    · rw [consume] at ok
      split at ok
      · rw [ih (unique.erase _) ok]
        by_cases eq : o = obj
        · subst obj
          simp [List.Nodup.not_mem_erase unique]
        · simp [List.mem_erase_of_ne eq,eq,Ne.symm eq]
      contradiction

end Ecma262.Runtime.Runner.Series.Rejections

namespace Ecma262.Runtime.Runner.Series.ScriptJobs
open Rejections

inductive Cause where
  | imports | tracker | unhandled | other
  deriving DecidableEq

/-- Refine a pending report only. A nonempty frontier takes priority
over any rejected Promises that a future import could still handle. -/
def cause (h : Heap) : Cause :=
  if !(h.loadRequests.isEmpty && h.dynamicRequests.isEmpty) then .imports
  else if synchronous {h with rejectionEvents := []} then
    match consume [] h.rejectionEvents with
    | none => .tracker
    | some [] => .other
    | some (_ :: _) => .unhandled
  else .other

def explain {rel : Heap → Outcome (ParseResult Completion) → Prop} : Search rel → Cause
  | .ok ⟨h,.ok (.ok (.normal _)),_,_⟩ => cause h
  | _ => .other

variable {rel : Heap → Outcome (ParseResult Completion) → Prop}
  {s : Search rel} {why : Cause}

theorem observed (seen : explain s = why) (specific : why ≠ .other) :
    ∃ h value, rel h (.ok (.ok (.normal value))) ∧ cause h = why ∧ classify s = .pending := by
  unfold explain at seen
  split at seen
  · rename_i h value _ trace
    refine ⟨h,value,trace,seen,?_⟩
    change (if Rejections.settled h then Status.normal else .pending) = _
    apply ite_eq_right
    intro ok
    obtain ⟨quiet,balanced⟩ := settled_iff.mp ok
    have all := synchronous_iff.mp quiet
    have graph : h.loadRequests = [] := all.2.2.2.2.2.1
    have dynamic : h.dynamicRequests = [] := all.2.2.2.2.1
    apply specific
    rw [← seen]
    simp [cause,graph,dynamic,empty_iff.mpr balanced]
  · exact False.elim (specific seen.symm)

theorem unhandled (bad : explain s = .unhandled) :
    classify s = .pending ∧ ∃ h value live,
      rel h (.ok (.ok (.normal value))) ∧ synchronous {h with rejectionEvents := []} = true ∧
      consume [] h.rejectionEvents = some live ∧ live ≠ [] ∧
      ∀ o, o ∈ live ↔ unmatched o h.rejectionEvents := by
  obtain ⟨h,value,path,eq,pending⟩ := observed bad (by decide)
  unfold cause at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i _ _ consumed
  exact ⟨pending,h,value,_,path,by assumption,consumed,by simp,fun o => by
    simpa using (last_active (o := o) (List.nodup_nil) consumed)⟩

theorem imports_blocked {δ : Dispatch} {r : Realm} {libs : List SourceText} {src : SourceText}
    {files : Deferred.Directory} {s : Search (fun h out =>
      Trace δ r libs src files h out ∧ Waiters.Verified δ.host.agentSignifier δ.host.agentCanSuspend h)}
    (bad : explain s = .imports) :
    classify s = .pending ∧ ∃ h value,
      Trace δ r libs src files h (.ok (.ok (.normal value))) ∧
      (h.loadRequests ≠ [] ∨ h.dynamicRequests ≠ []) ∧ Deferred.pick files h = none := by
  obtain ⟨h,value,path,eq,pending⟩ := observed bad (by decide)
  refine ⟨pending,h,value,path.1,?_,?_⟩
  · unfold cause at eq
    split at eq
    · rename_i blocked
      simpa using blocked
    · split at eq <;> try contradiction
      split at eq <;> contradiction
  · cases path.1 with
    | finished _ _ _ jobs => exact jobs.schedule.ends.2.2.2

theorem invalid_tracker (bad : explain s = .tracker) :
    classify s = .pending ∧ ∃ h value,
      rel h (.ok (.ok (.normal value))) ∧
      ∀ later, ¬Balanced [] (h.rejectionEvents ++ later) := by
  obtain ⟨h,value,path,eq,pending⟩ := observed bad (by decide)
  unfold cause at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i consumed
  exact ⟨pending,h,value,path,fun later => by
    rw [← empty_iff,consume_append,consumed]
    simp⟩

end Ecma262.Runtime.Runner.Series.ScriptJobs

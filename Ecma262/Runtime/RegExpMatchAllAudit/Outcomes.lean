module

public import Ecma262.Runtime.RegExpMatchAllAudit.Next

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords RegExpReplaceAudit Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {err : Abrupt}
    {h f z : Heap} {v : Value} {done : Bool}
    {obj id m : ObjectId} {c : Cell} {it : RegExpIterator} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem emit.never (bad : emit r v done h f (.error err)) : False := by
  obtain ⟨_,_,_,eq⟩ := bad
  contradiction

theorem emit.fresh_result (output : emit r v done h f out) :
    ∃ id, h.objects id = none ∧ f.objects id = some (hasDone r v done) ∧
      out = .ok (.object id) := by
  obtain ⟨_,free,rfl,rfl⟩ := output
  exact ⟨_,free,Heap.get_set ..,rfl⟩

theorem emit.preserve (output : emit r v done h f out) (found : h.objects obj = some c) :
    f.objects obj = some c := by
  obtain ⟨i,free,rfl,rfl⟩ := output
  have ne : obj ≠ i := by rintro rfl; rw [free] at found; cases found
  simp only [publish,Heap.get_other _ _ _ _ ne,found]

theorem marked {v : Value} {done : Bool} :
    followed (mark obj it) (fun _ => emit r v done) h f out ↔
      ∃ latest, h.objects obj = some latest ∧
        emit r v done (h.set obj (finish latest it)) f out := by
  constructor
  · simp only [followed,mark_iff]
    rintro (⟨_,_,⟨_,found,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,found,more⟩
  · rintro ⟨_,found,more⟩
    exact .inl ⟨_,(),mark_iff.mpr ⟨_,found,rfl,rfl⟩,more⟩

/-- The three outcomes of RegExpExec for an unfinished iterator. Only
an object under the global flag can reach a read of the match string.
The returned identity is the original match, even if code ran in Get. -/
theorem step_cases (active : it.done = false) :
    step δ r obj it h f out ↔
      (∃ e, execute δ r it.matcher it.string h f (.error e) ∧ out = .error e) ∨
      (∃ mid latest, execute δ r it.matcher it.string h mid (.ok none) ∧
        mid.objects obj = some latest ∧ emit r .undefined true (mid.set obj (finish latest it)) f out) ∨
      (∃ mid m, execute δ r it.matcher it.string h mid (.ok (some m)) ∧
        if it.global then followed (observeMatch δ r it m) (fun _ => emit r (.object m) false) mid f out
        else ∃ latest, mid.objects obj = some latest ∧
          emit r (.object m) false (mid.set obj (finish latest it)) f out) := by
  rw [step,active,ite_eq_right (by decide)]
  constructor
  · rintro (⟨mid,matched,ex,more⟩|failed)
    · cases matched with
      | none =>
        obtain ⟨_,found,ok⟩ := marked.mp more
        exact .inr (.inl ⟨_,_,ex,found,ok⟩)
      | some m =>
        refine .inr (.inr ⟨_,_,ex,?_⟩)
        simp only [branch] at more
        split at more <;> simp only [*,ite_true] <;> first | exact more | exact marked.mp more
    · exact .inl failed
  · rintro (failed|⟨_,_,ex,found,ok⟩|⟨_,m,ex,more⟩)
    · exact .inr failed
    · exact .inl ⟨_,none,ex,marked.mpr ⟨_,found,ok⟩⟩
    · refine .inl ⟨_,some m,ex,?_⟩
      simp only [branch]
      split at more <;> simp only [*,ite_true] <;> first | exact more | exact marked.mpr more

/-- Abrupt completion never causes an extra [[Done]] write.
The exact last heap is whichever callback, conversion or setter failed. -/
theorem step_error :
    step δ r obj it h f (.error err) ↔ it.done = false ∧
      (execute δ r it.matcher it.string h f (.error err) ∨
       (it.global = true ∧ ∃ mid m, execute δ r it.matcher it.string h mid (.ok (some m)) ∧
         (matchText δ r m mid f (.error err) ∨
          ∃ after, matchText δ r m mid after (.ok JSString.empty) ∧
            (readLength δ r it.matcher (key "lastIndex") after f (.error err) ∨
             ∃ pre i, readLength δ r it.matcher (key "lastIndex") after pre (.ok i) ∧
               writeIndex δ it.matcher (.ofInt (RegExp.advanceStringIndex it.string i it.fullUnicode))
                 pre f (.error err))))) := by
  cases active : it.done with
  | true => simp [step,active,emit]
  | false =>
    rw [step_cases active]
    simp only [observeMatch,followed_error,advanceIfEmpty]
    constructor
    · rintro (⟨_,bad,eq⟩|⟨_,_,_,_,bad⟩|⟨_,_,got,more⟩)
      · cases eq; exact ⟨True.intro,.inl bad⟩
      · exact (emit.never bad).elim
      split at more
      next yes =>
        refine ⟨True.intro,.inr ⟨yes,_,_,got,?_⟩⟩
        rcases more with (bad|⟨_,_,_,bad⟩)
        · rcases bad with (bad|⟨_,text,get,bad⟩)
          · exact .inl bad
          split at bad
          next empty =>
            have eq : text = JSString.empty := Subtype.ext empty
            subst text
            exact .inr ⟨_,get,followed_error.mp bad⟩
          next => cases bad.2
        · exact (emit.never bad).elim
      next => obtain ⟨_,_,bad⟩ := more; exact (emit.never bad).elim
    · rintro ⟨_,bad|⟨global,_,_,got,more⟩⟩
      · exact .inl ⟨_,bad,rfl⟩
      refine .inr (.inr ⟨_,_,got,?_⟩)
      rw [ite_eq_left global]
      rcases more with bad|⟨after,empty,bad⟩
      · exact .inl (.inl bad)
      exact .inl (.inr ⟨_,_,empty,by rw [ite_eq_left (show JSString.empty.val = [] from rfl)]; exact followed_error.mpr bad⟩)

end Ecma262.Runtime.RegExpMatchAllAudit

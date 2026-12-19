module

public import Ecma262.Runtime.SubstitutionAudit.Named
public import Ecma262.Runtime.SubstitutionAudit.Suffix

@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords
open TemplateAudit (concatenate)
open StringFn (replace)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {h f mid : Heap} {s needle previous : JSString}
    {obj fn : ObjectId} {replacement recv search : Value} {all : Bool}
    {err : Abrupt} {out : Outcome Value} {i start : Nat} {positions : List Nat}

theorem coercible_first (bad : recv = .undefined ∨ recv = .null) :
    run δ (replace r recv search replacement all) = ReferenceRecords.failure .typeError := by
  rw [run_replace]
  unfold algorithm
  rcases bad with rfl|rfl <;> exact followed_failure _ _

/-- A successful custom method lookup bypasses all ordinary coercions.
Only replaceAll performs the preceding global check. -/
theorem custom {answer : Heap}
    (guarded : if all then global δ r obj h mid (.ok ()) else mid = h)
    (found : getReplacer δ r obj mid answer (.ok (some fn)))
    (called : dispatchCall δ (.object fn) (.object obj) [recv,replacement] answer f out)
    (valid : require recv h h (.ok ())) :
    Runs δ h (replace r recv (.object obj) replacement all) f out := by
  change run δ _ h f out
  rw [run_replace,algorithm]
  have invoke : lookup δ r recv replacement all obj mid f out :=
    .inl ⟨answer,some fn,found,called⟩
  refine .inl ⟨h,(),valid,?_⟩
  cases all
  · change mid = h at guarded
    subst mid
    exact invoke
  · exact .inl ⟨mid,(),guarded,invoke⟩

theorem flags_first (valid : require recv h h (.ok ()))
    (failed : global δ r obj h f (.error err)) :
    Runs δ h (replace r recv (.object obj) replacement true) f (.error err) := by
  change run δ _ h f _
  rw [run_replace,algorithm]
  exact .inl ⟨_,(),valid,.inr ⟨_,failed,rfl⟩⟩

/-- A missing g after successful ToString is a TypeError at that
heap. Neither the @@replace lookup nor a receiver coercion follows. -/
theorem nonglobal {a b : Heap} {v : Value} {flags : JSString}
    (isRE : regexp δ r obj h a (.ok true))
    (read : method δ obj (.get (key "flags") (.object obj)) a b (.ok v))
    (ok : require v b b (.ok ())) (value : str δ r v b f (.ok flags))
    (missing : flags.val.contains 103 = false) :
    global δ r obj h f (.error (.fault .typeError)) := by
  refine .inl ⟨a,true,isRE,.inl ⟨b,v,read,.inl ⟨b,(),ok,.inl ⟨f,flags,value,?_⟩⟩⟩⟩
  simp only [missing,Bool.false_eq_true,ite_false]
  exact ⟨rfl,rfl⟩

theorem callable (live : h.objects fn = some c) (callable : c.callable = true) :
    Runs δ h (replace r (.string s) (.string needle) (.object fn) all) f out ↔
      applyHits δ r s needle (.object fn) none all h f out := by
  change run δ _ _ _ _ ↔ _
  rw [run_replace]
  change (followed (success ()) fun _ =>
    followed (success s) fun a =>
    followed (success needle) fun b =>
    followed (slot Cell.callable (.object fn)) fun yes =>
      if yes then applyHits δ r a b (.object fn) none all
      else followed (str δ r (.object fn)) fun t =>
        applyHits δ r a b (.object fn) (some t) all) h f out ↔ _
  simp only [followed_success,slot,CallAudit.followed_assoc]
  constructor
  · rintro (⟨_,cell,⟨cell',seen,rfl,eq⟩,rest⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq
      rw [live] at seen
      cases seen
      simpa only [callable,ite_true] using rest
    · contradiction
  · intro run
    exact .inl ⟨_,c,⟨_,live,rfl,rfl⟩,by simpa only [callable,ite_true] using run⟩

theorem callback_error :
    insert δ r s needle replacement none i h f (.error err) ↔
      dispatchCall δ replacement .undefined [.string needle,.number (Number.ofInt i),.string s]
        h f (.error err) ∨
      ∃ after v, dispatchCall δ replacement .undefined
        [.string needle,.number (Number.ofInt i),.string s] h after (.ok v) ∧
        str δ r v after f (.error err) := followed_error

/-- This applies at any position, including after an arbitrary prefix.
The call and its coercion are evaluated before checking the combined
length. Even an unavoidable overflow cannot suppress this throw. -/
theorem stop_on_throw (bad : insert δ r s needle replacement none i h f (.error err)) :
    edits δ r s needle replacement none (i::positions) previous start h f (.error err) := by
  rw [edits,followed_error]
  exact .inl bad

theorem preserved_too_long
    (tooLong : 2^53 ≤ previous.val.length + ((s.val.drop start).take (i-start)).length) :
    edits δ r s needle replacement none (i::positions) previous start h f out ↔
      ∃ e, insert δ r s needle replacement none i h f (.error e) ∧ out = .error e := by
  rw [edits,followed]
  apply or_iff_right
  rintro ⟨_,_,_,⟨_,_,ok,_⟩|⟨_,bad,_⟩⟩
  · obtain ⟨_,text,eq,_⟩ := ok
    have small := text.property
    rw [eq,List.length_append,List.length_append] at small
    omega
  · exact concat_error bad

/-- The first callback's entire effect, including Get/Call effects in
its ToString, is visible at the second one. A callback may mutate the
heap but cannot add, remove or move a position in the source string. -/
theorem callback_next {part joined : JSString}
    (done : insert δ r s needle replacement none i h mid (.ok part))
    (fits : joined.val = previous.val ++ (s.val.drop start).take (i-start) ++ part.val)
    (rest : edits δ r s needle replacement none positions joined (i + needle.val.length)
      mid f out) :
    edits δ r s needle replacement none (i::positions) previous start h f out := by
  rw [edits]
  exact .inl ⟨_,_,done,.inl ⟨_,_,concat_ok.mpr ⟨rfl,fits⟩,rest⟩⟩

end Ecma262.Runtime.SubstitutionAudit

module

public import Ecma262.Runtime.ArrayCallbacks.Mutation

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

variable {op : Method} {e : Abrupt} {mode : Mode}

/-- Callability is observed after length conversion. Looking up this
internal flag has no effects, and is never repeated by the validation step. -/
theorem check_ok : check cb h final (.ok ()) ↔
    final = h ∧ ∃ fn c, cb = .object fn ∧ h.objects fn = some c ∧ c.callable = true := by
  cases cb <;> simp only [check,slot,followed_success,Bool.false_eq_true,ite_false,
    ReferenceRecords.failure,reduceCtorEq,false_and,and_false,exists_false]
  rw [followed_ok]
  constructor
  · rintro ⟨m,yes,slot,done⟩
    obtain ⟨_,c,⟨_,live,rfl,eq⟩,rfl,equal⟩ := followed_ok.mp slot
    cases eq
    cases yes
    · cases done.2
    · exact ⟨done.1,_,_,rfl,live,(Except.ok.inj equal).symm⟩
  · rintro ⟨rfl,_,c,eq,live,ok⟩
    cases eq
    exact ⟨_,true,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,rfl,congrArg Except.ok ok.symm⟩,rfl,rfl⟩

theorem check_error : check cb h final (.error e) ↔
    final = h ∧ slot Cell.callable cb h h (.ok false) ∧ e = .fault .typeError := by
  cases cb <;> simp only [check,slot,followed_success,Bool.false_eq_true,ite_false,
    ReferenceRecords.failure,success,Except.error.injEq,true_and]
  simp only [followed_error,followed_ok,objectSlot,success]
  constructor
  · rintro ((⟨_,_,_,bad⟩|⟨_,_,_,_,bad⟩)|⟨m,yes,⟨_,c,⟨_,live,rfl,eq⟩,rfl,equal⟩,done⟩)
    · contradiction
    · contradiction
    cases eq
    cases yes
    · exact ⟨done.1,⟨_,c,⟨_,live,rfl,rfl⟩,rfl,equal⟩,Except.error.inj done.2⟩
    · cases done.2
  · rintro ⟨rfl,seen,rfl⟩
    exact .inr ⟨_,false,seen,rfl,rfl⟩

theorem normal : effect δ r op recv args h final (.ok v) ↔
    ∃ o len m z mode,
      ArrayPublic.receiver δ r recv h m (.ok (o,len)) ∧ len < 2^53 ∧
      check (argument args 0) m m (.ok ()) ∧
      resultMode δ r o len op m z (.ok mode) ∧
      scan δ ⟨r,o,argument args 0,argument args 1,mode⟩ 0 len 0 z final (.ok v) := by
  simp only [effect,followed_ok]
  constructor
  · rintro ⟨_,⟨o,len⟩,take,_,⟨⟩,valid,_,_,init,rest⟩
    cases (check_ok.mp valid).1
    exact ⟨_,_,_,_,_,take,ArrayPublic.bound take,valid,init,rest⟩
  · rintro ⟨_,_,_,_,_,take,_,valid,init,rest⟩
    exact ⟨_,_,take,_,_,valid,_,_,init,rest⟩

/-- All failure points, with no implicit rollback. An abrupt setup skips
the traversal. A traversal failure has the exact prefix and final failed
step given by scan_error, probe_error, defined and compacted. -/
theorem abrupt : effect δ r op recv args h final (.error e) ↔
    ArrayPublic.receiver δ r recv h final (.error e) ∨
    ∃ o len m, ArrayPublic.receiver δ r recv h m (.ok (o,len)) ∧ len < 2^53 ∧
      (check (argument args 0) m final (.error e) ∨
       check (argument args 0) m m (.ok ()) ∧
        (resultMode δ r o len op m final (.error e) ∨
         ∃ z mode, resultMode δ r o len op m z (.ok mode) ∧
          scan δ ⟨r,o,argument args 0,argument args 1,mode⟩ 0 len 0 z final (.error e))) := by
  simp only [effect,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨o,len⟩,take,rest⟩
    refine ⟨_,_,_,take,ArrayPublic.bound take,?_⟩
    rcases rest with bad|⟨_,⟨⟩,valid,later⟩
    · exact .inl bad
    · cases (check_ok.mp valid).1
      exact .inr ⟨valid,later⟩
  · rintro ⟨_,_,_,take,_,bad|⟨valid,later⟩⟩
    · exact ⟨_,_,take,.inl bad⟩
    · exact ⟨_,_,take,.inr ⟨_,_,valid,later⟩⟩

/-- A non-quantifier must visit the entire original index range to
return. No early return is permitted after a successful callback. -/
theorem complete {a : Visit} (no : ∀ b, a.mode ≠ Mode.test b) :
    scan δ a 0 len 0 h final (.ok v) ↔
      ∃ log, log.length = len ∧ Prefix δ a 0 0 h log final ∧ v = a.mode.finish := by
  rw [scan_ok]
  exact or_iff_left (by rintro ⟨_,_,_,_,_,_,_,_,test,_⟩; exact no _ test)

end Ecma262.Runtime.ArrayCallbacks

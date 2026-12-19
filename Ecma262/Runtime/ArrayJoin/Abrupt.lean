module

public import Ecma262.Runtime.ArrayJoin.Display

@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}


variable {separator : Value}

/-- Finite throw at the first unsuccessful field. All getters,
callbacks and conversions before that field have already happened. -/
def stopped (δ : Dispatch) (r : Realm) (o : ObjectId) (n : Nat) (sep : JSString)
    (name : Option Key) (h z : Heap) (err : Abrupt) :=
  ∃ parts, Trace (visit δ r o name []) 0 n h z parts (some err) ∧
    (parts.map (fun s => s.val.length)).sum + parts.length * sep.val.length < 2^53

theorem result_error :
    result δ r o n sep name h final (.error err) ↔ stopped δ r o n sep name h final err := by
  simp only [result,← run_indexed,followed_error,success,run,abrupt,stopped]
  simp

theorem result_ok :
    result δ r o n sep name h final (.ok v) ↔
      ∃ parts, Trace (visit δ r o name []) 0 n h final parts none ∧
        ∃ text : JSString, text.val = List.intercalate sep.val (parts.map Subtype.val) ∧
          v = .string text := by
  simp only [result,← run_indexed,followed_ok,success,run,normal,Except.ok.injEq]
  constructor
  · rintro ⟨_,text,⟨xs,trace,units⟩,rfl,rfl⟩
    exact ⟨xs,trace,text,units,rfl⟩
  · rintro ⟨xs,trace,text,units,rfl⟩
    exact ⟨_,_,⟨xs,trace,units⟩,rfl,rfl⟩

theorem join_error :
    Runs δ h (ArrayFn.join r recv separator) final (.error err) ↔
    ArrayPublic.receiver δ r recv h final (.error err) ∨
    ∃ m o n, ArrayPublic.receiver δ r recv h m (.ok (o,n)) ∧
      (delimiter δ r separator m final (.error err) ∨
      ∃ z sep, delimiter δ r separator m z (.ok sep) ∧ stopped δ r o n sep none z final err) := by
  change run δ _ _ _ _ ↔ _
  simp only [run_join,join,followed_error,Prod.exists,result_error]

theorem locale_error :
    Runs δ h (ArrayFn.toLocaleString r recv) final (.error err) ↔
    ArrayPublic.receiver δ r recv h final (.error err) ∨
    ∃ m o n, ArrayPublic.receiver δ r recv h m (.ok (o,n)) ∧
      stopped δ r o n r.localizedListSeparator (some (key "toLocaleString")) m final err := by
  change run δ _ _ _ _ ↔ _
  simp only [run_locale,locale,followed_error,Prod.exists,result_error]

/-- Even if the length getter returned zero, separator conversion
still runs and may throw with a changed heap. -/
theorem zero_throw (len : ArrayPublic.receiver δ r recv h mid (.ok (o,0)))
    (fail : delimiter δ r separator mid final (.error err)) :
    Runs δ h (ArrayFn.join r recv separator) final (.error err) :=
  join_error.mpr (.inr ⟨_,_,_,len,.inl fail⟩)

theorem zero_symbol {s : SymbolId} (len : ArrayPublic.receiver δ r recv h mid (.ok (o,0))) :
    Runs δ h (ArrayFn.join r recv (.symbol s)) mid (.error (.fault .typeError)) :=
  zero_throw len ⟨rfl,rfl⟩

end Ecma262.Runtime.ArrayJoin

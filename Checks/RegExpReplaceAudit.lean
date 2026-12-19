import Ecma262.Runtime.RegExpReplaceAudit
import Ecma262.Runtime.Builtins

namespace Checks.RegExpReplaceAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords
open RegExpSymbolFn (collect substitute replaceResult callbackArgs fullUnicode Output)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj result fn : ObjectId} {h mid f : Heap}
    {s text : JSString} {err : Abrupt} {prior : Output} {data : Observation}

theorem builtin (fn : ObjectId) (recv : Value) (args : List Value) (opts : ScriptSyntax.Options) :
    run δ (builtinCall r fn (.regExpMethod .replace) recv args opts) =
      algorithm δ r recv (argument args 0) (argument args 1) := method_replace

theorem bad_receiver (arg repl : Value) :
    run δ (regExpReplace r .null arg repl) = ReferenceRecords.failure .typeError :=
  run_replace

theorem throws_before_flags (sym : SymbolId) :
    run δ (regExpReplace r (.object obj) (.string s) (.symbol sym)) =
      ReferenceRecords.failure .typeError := by
  rw [run_replace]
  change (followed (success s) fun input => followed (followed (success false)
    fun b => if b then success (RegExpSymbolFn.Replacement.callback (.symbol sym))
      else followed (ReferenceRecords.failure .typeError)
        (fun t => success (RegExpSymbolFn.Replacement.template t))) fun repl =>
      followed (readFlags δ r obj) fun flags =>
      followed (collection δ r obj input (flags.val.contains 103) (fullUnicode flags))
        fun results => output δ r input repl results {}) = _
  simp only [followed_success,Bool.false_eq_true,ite_false,followed_failure]

theorem failed_reset {u : Bool}
    (refused : method δ obj (.set (key "lastIndex") (.number .zero) (.object obj))
      h f (.ok false)) :
    Runs δ h (collect r obj s true u) f (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [run_collection,collection,ite_eq_left rfl,followed_error]
  exact .inl (.inl ⟨f,false,refused,rfl,rfl⟩)

theorem nonglobal (ran : execute δ r obj s h f (.ok (some result))) (unicode : Bool) :
    Runs δ h (collect r obj s false unicode) f (.ok [result]) := by
  change run δ _ _ _ _
  rw [single]
  exact .inl ⟨_,_,ran,rfl,rfl⟩

theorem reused_result {a b c : Heap} {u : Bool}
    (start : writeIndex δ obj .zero h a (.ok ()))
    (one : globalStep δ r obj s u a b (.ok (some result)))
    (two : globalStep δ r obj s u b c (.ok (some result)))
    (stop : globalStep δ r obj s u c f (.ok none)) :
    Runs δ h (collect r obj s true u) f (.ok [result,result]) := by
  change run δ _ _ _ _
  rw [run_collection,collection,ite_eq_left rfl]
  exact .inl ⟨_,_,start,.more one (.more two (.done stop))⟩

private def mixed : JSString := ⟨[0xd834,0xdd1e,0xd834,97,0xdd1e],by decide⟩

theorem advance_points :
    RegExp.advanceStringIndex mixed 0 (fullUnicode (lit "gu")) = 2 ∧
    RegExp.advanceStringIndex mixed 0 (fullUnicode (lit "gv")) = 2 ∧
    RegExp.advanceStringIndex mixed 0 (fullUnicode (lit "g")) = 1 ∧
    RegExp.advanceStringIndex mixed 1 true = 2 ∧
    RegExp.advanceStringIndex mixed 2 true = 3 ∧
    RegExp.advanceStringIndex mixed 4 true = 5 ∧
    RegExp.advanceStringIndex mixed 5 true = 6 ∧
    RegExp.advanceStringIndex mixed (2^53-1) true = 2^53 := by decide +kernel

theorem empty_eof {a b : Heap} {u : Bool}
    (get : readKey δ result (key "0") h a (.ok (.string JSString.empty)))
    (endIndex : readLength δ r obj (key "lastIndex") a b (.ok s.val.length))
    (set : writeIndex δ obj (Number.ofInt (s.val.length+1 : Nat)) b f (.ok ())) :
    Runs δ h (do
      let m ← RegExpSymbolFn.matchedString r result
      RegExpSymbolFn.advanceEmpty r obj s u m) f (.ok ()) := by
  change run δ _ _ _ _
  simp only [Bind.bind,run_bind,run_matchText,run_advance]
  have empty : matchText δ r result h a (.ok JSString.empty) :=
    .inl ⟨_,_,get,rfl,rfl⟩
  refine .inl ⟨_,_,empty,?_⟩
  dsimp only
  rw [advanceIfEmpty,ite_eq_left (show JSString.empty.val = [] from rfl)]
  refine .inl ⟨_,_,endIndex,?_⟩
  have endStep : RegExp.advanceStringIndex s s.val.length u = s.val.length + 1 := by
    simp [RegExp.advanceStringIndex]; intro; omega
  dsimp only
  rw [endStep]
  exact set

theorem ordered_captures
    (one : readKey δ result (key "1") h mid (.ok .undefined))
    (two : readKey δ result (key "2") mid f (.ok (.string text))) :
    Runs δ h (RegExpSymbolFn.getCaptures r result 2) f (.ok [none,some text]) := by
  change run δ _ _ _ _
  rw [run_captures (by decide),captures]
  have first : capture δ r result 1 h mid (.ok none) :=
    .inl ⟨h,key "1",⟨rfl,_,rfl,lit "1",rfl,by decide +kernel⟩,.inl ⟨_,_,one,rfl,rfl⟩⟩
  have second : capture δ r result 2 mid f (.ok (some text)) :=
    .inl ⟨mid,key "2",⟨rfl,_,rfl,lit "2",rfl,by decide +kernel⟩,
      .inl ⟨_,_,two,.inl ⟨f,text,⟨rfl,rfl⟩,rfl,rfl⟩⟩⟩
  exact .inl ⟨_,_,first,.inl ⟨_,_,second,rfl,rfl⟩⟩

theorem first_capture_throw
    (one : readKey δ result (key "1") h f (.error err)) {n : Nat} (bound : n+1 < 2^53) :
    Runs δ h (RegExpSymbolFn.getCaptures r result (n+1)) f (.error err) := by
  change run δ _ _ _ _
  rw [run_captures bound,captures,followed_error]
  exact .inl (capture_error.mpr ⟨key "1",⟨lit "1",rfl,by decide +kernel⟩,.inl one⟩)

theorem missing_number :
    callbackArgs (lit "a") s 2 [none,some (lit "b")] .undefined =
      [.string (lit "a"), .undefined, .string (lit "b"), .number (Number.ofInt 2), .string s] := rfl

theorem null_groups_callback {pos : Nat} :
    run δ (substitute r (.callback (.object fn)) text s pos [none] .null) =
      followed (dispatchCall δ (.object fn) .undefined
        [.string text,.undefined,.number (Number.ofInt pos),.string s,.null])
        (SubstitutionAudit.str δ r) := run_substitute

theorem null_groups_template {pos : Nat} :
    run δ (substitute r (.template (lit "literal")) text s pos [none] .null) =
      ReferenceRecords.failure .typeError := by
  rw [run_substitute,substitution,ite_eq_right (by simp),objectFor,followed_failure]

theorem repeated_named :
    run δ (substitute r (.template (lit "$<name>$<name>")) text s 0 [] (.object obj)) =
      followed (SubstitutionAudit.group δ r obj (lit "name")) fun first =>
      followed (SubstitutionAudit.group δ r obj (lit "name")) fun second =>
        TemplateAudit.concatenate (first.val ++ second.val) :=
  repeated_name (by decide) rfl

theorem overlapping_callback_throw
    (read : observe δ r s result h mid (.ok data))
    (called : dispatchCall δ (.object fn) .undefined
      (callbackValues data.text s data.position data.numbered data.named) mid f (.error err)) :
    Runs δ h (replaceResult r s (.callback (.object fn))
      {next := data.position + 1} result) f (.error err) :=
  edit_error.mpr (.inr ⟨_,_,read,.inr ⟨_,called,rfl⟩⟩)

theorem overlapping_callback_conversion
    {after : Heap} {value : Value}
    (read : observe δ r s result h mid (.ok data))
    (called : dispatchCall δ (.object fn) .undefined
      (callbackValues data.text s data.position data.numbered data.named) mid after (.ok value))
    (converted : SubstitutionAudit.str δ r value after f (.ok text)) :
    let prior : Output := {next := data.position + 1}
    Runs δ h (replaceResult r s (.callback (.object fn)) prior result) f (.ok prior) :=
  overlap read (Nat.lt_succ_self _) (.inl ⟨_,_,called,converted⟩)

theorem oversized_match :
    let data : Observation := ⟨lit "long",1,[],.undefined⟩
    let after : Output := ⟨lit "aY",5⟩
    commit (lit "ab") {} data (lit "Y") h h (.ok after) ∧
    Runs δ h (RegExpSymbolFn.finish (lit "ab") after) h (.ok (.string (lit "aY"))) := by
  intro data after
  constructor
  · rw [commit_ok]
    exact ⟨rfl,by rw [ite_eq_right (by decide)]; exact ⟨by decide +kernel,rfl⟩⟩
  · change run δ _ _ _ _
    rw [run_finish,SubstitutionAudit.rendered_iff]
    exact ⟨rfl,lit "aY",by decide +kernel,rfl⟩

end Checks.RegExpReplaceAudit

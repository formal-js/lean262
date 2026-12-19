import Ecma262.Runtime.RegExpSplitAudit

namespace Checks.RegExpSplitAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords RegExpSymbolFn
open RegExpReplaceAudit (readLength readKey writeIndex execute readFlags)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {obj ctor splitter a fn outer matched : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h m z b c d : Heap} {err : Abrupt} {s : JSString}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem installed_non_object (link : Link r h fn) (fresh : h.objects a = none) :
    Runs dispatch h (call (.object fn) .null [.symbol r.splitSymbol])
      (h.set a (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object a))) := by
  apply link.call_iff.mpr
  refine ⟨enter h r fn,_,.fault .typeError,⟨rfl,rfl⟩,⟨a,fresh,rfl,rfl⟩,rfl⟩

theorem delegated_symbol (live : StringAudit.Role.Spec r h (.method .split) outer)
    (link : Link r h fn) (reg : Inherits r h obj) (fresh : h.objects a = none) :
    Runs dispatch h (call (.object outer) (.symbol r.splitSymbol) [.object obj,.number .zero])
      (h.set a (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object a))) := by
  apply (public_handoff live link reg rfl).mpr
  let first := enter h r outer
  let inner := enter first r fn
  let after := first.set a (errorCell (r.errorProto (.native .typeError)))
  refine ⟨after,after,.thrown (.object a),?_,⟨rfl,rfl⟩,rfl⟩
  exact ⟨inner,_,.fault .typeError,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,⟨a,fresh,rfl,rfl⟩,rfl⟩

/-- With a zero limit there is still a species construction with "vy"
and a fresh result array. No attempt to execute the splitter is needed. -/
theorem zero_public (live : StringAudit.Role.Spec r h (.method .split) outer)
    (link : Link r h fn) (reg : Inherits r h obj)
    (selected : PromiseAudit.species dispatch r obj r.regExpConstructor
      (enter (enter h r outer) r fn) b (.ok ctor))
    (flags : readFlags dispatch r obj b c (.ok (lit "v")))
    (made : method dispatch ctor (.construct [.object obj,.string (lit "vy")] ctor)
      c d (.ok splitter)) (free : d.objects a = none) :
    Runs dispatch h (call (.object outer) (.string s) [.object obj,.number .zero])
      {d.set a (ArrayInstances.initial r 0) with contexts := h.contexts} (.ok (.object a)) := by
  apply (public_handoff live link reg rfl).mpr
  let first := enter h r outer
  let inner := enter first r fn
  let final := d.set a (ArrayInstances.initial r 0)
  refine ⟨{final with contexts := first.contexts},⟨final,?_,rfl⟩,rfl⟩
  have sticky : newFlags (lit "v") c c (.ok (lit "vy")) := flags_ok.mpr ⟨rfl,rfl⟩
  have zero : StringAudit.splitLimit dispatch r (.number .zero) final final (.ok 0) :=
    .inl ⟨final,_,⟨rfl,rfl⟩,rfl,by
      change (Except.ok 0 : Outcome Nat) = .ok (Number.ofInt
        (toFixedSizeInteger (.finite Number.zero.intForBits) false 32 (by decide))).toUint32
      exact congrArg Except.ok (by decide +kernel)⟩
  exact .inl ⟨inner,s,⟨rfl,rfl⟩,.inl ⟨_,_,selected,.inl ⟨_,_,flags,.inl ⟨_,_,sticky,
    .inl ⟨_,_,made,.inl ⟨final,a,⟨a,free,rfl,rfl⟩,.inl ⟨_,_,zero,rfl,rfl⟩⟩⟩⟩⟩⟩⟩

theorem limit_symbol_after_alloc
    (selected : PromiseAudit.species δ r obj r.regExpConstructor h b (.ok ctor))
    (flags : readFlags δ r obj b c (.ok (lit "gy")))
    (made : method δ ctor (.construct [.object obj,.string (lit "gy")] ctor)
      c d (.ok splitter)) (free : d.objects a = none) :
    Runs δ h (regExpSplit r (.object obj) (.string s) (.symbol r.splitSymbol))
      (d.set a (ArrayInstances.initial r 0)) (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [run_split]
  have sticky : newFlags (lit "gy") c c (.ok (lit "gy")) := flags_ok.mpr ⟨rfl,rfl⟩
  let final := d.set a (ArrayInstances.initial r 0)
  have bad : StringAudit.splitLimit δ r (.symbol r.splitSymbol) final final (.error (.fault .typeError)) :=
    .inr ⟨_,⟨rfl,rfl⟩,rfl⟩
  exact .inl ⟨h,s,⟨rfl,rfl⟩,.inl ⟨_,_,selected,.inl ⟨_,_,flags,.inl ⟨_,_,sticky,
    .inl ⟨_,_,made,.inl ⟨final,a,⟨a,free,rfl,rfl⟩,.inr ⟨_,bad,rfl⟩⟩⟩⟩⟩⟩⟩


private def pair : JSString := ⟨[0xd834,0xdd1e,97],by decide⟩

theorem empty_match_at_start (unicode : Bool)
    (set : writeIndex δ splitter (.ofInt 0) h b (.ok ()))
    (matchedAtZero : execute δ r splitter pair b c (.ok (some matched)))
    (read : readLength δ r splitter (key "lastIndex") c z (.ok 0)) :
    Runs δ h (splitStep r splitter a pair unicode 3 {}) z
      (.ok (.inl ⟨0,if unicode then 2 else 1,0⟩)) := by
  change run δ _ _ _ _
  rw [run_step,step,ite_eq_right (by decide)]
  refine .inl ⟨_,_,set,.inl ⟨_,_,matchedAtZero,.inl ⟨_,_,read,?_⟩⟩⟩
  cases unicode <;> exact ⟨rfl,rfl⟩

theorem same_end_after_skip
    (set : writeIndex δ splitter (.ofInt 1) h b (.ok ()))
    (matchOne : execute δ r splitter (lit "ab") b c (.ok (some matched)))
    (read : readLength δ r splitter (key "lastIndex") c z (.ok 0)) :
    Runs δ h (splitStep r splitter a (lit "ab") false 2 ⟨0,1,0⟩) z
      (.ok (.inl ⟨0,2,0⟩)) := by
  change run δ _ _ _ _
  rw [run_step,step,ite_eq_right (by decide)]
  exact .inl ⟨_,_,set,.inl ⟨_,_,matchOne,.inl ⟨_,_,read,rfl,rfl⟩⟩⟩

/-- The capture count might have a throwing getter. No length Get
is performed when the preceding substring uses the final position. -/
theorem substring_limit
    (set : writeIndex δ splitter (.ofInt 1) h b (.ok ()))
    (hit : execute δ r splitter (lit "ab") b c (.ok (some matched)))
    (read : readLength δ r splitter (key "lastIndex") c d (.ok 27))
    (write : push δ a 0 (.string (lit "a")) d z (.ok ())) :
    Runs δ h (splitStep r splitter a (lit "ab") false 1 ⟨0,1,0⟩) z (.ok (.inr ())) := by
  change run δ _ _ _ _
  rw [run_step,step,ite_eq_right (by decide)]
  exact .inl ⟨_,_,set,.inl ⟨_,_,hit,.inl ⟨_,_,read,.inl ⟨_,_,write,rfl,rfl⟩⟩⟩⟩

theorem trailing_empty
    (write : push δ a 1 (.string JSString.empty) h z (.ok ())) :
    Runs δ h (splitStep r splitter a (lit "x") true 2 ⟨1,1,1⟩) z (.ok (.inr ())) := by
  change run δ _ _ _ _
  rw [run_step,step,ite_eq_left (by decide)]
  exact .inl ⟨_,_,write,rfl,rfl⟩

theorem raw_captures_truncated (sym : SymbolId)
    (len : readLength δ r matched lengthKey h b (.ok (2^53-1)))
    (one : readKey δ matched (key "1") b c (.ok .undefined))
    (keep : push δ a 1 .undefined c d (.ok ()))
    (two : readKey δ matched (key "2") d m (.ok (.symbol sym)))
    (also : push δ a 2 (.symbol sym) m z (.ok ())) :
    Runs δ h (splitCaptures r matched a 1 3) z (.ok 3) := by
  change run δ _ _ _ _
  rw [run_captures,captures]
  refine .inl ⟨_,_,len,?_⟩
  dsimp only
  rw [show amount 1 3 (2^53-1-1) = 2 by decide,copy,copy,copy]
  have first : transfer δ matched a 1 1 b d (.ok ()) :=
    (transfer_iff (by decide)).mpr ⟨key "1",⟨lit "1",rfl,by decide +kernel⟩,.inl ⟨_,_,one,keep⟩⟩
  have second : transfer δ matched a 2 2 d z (.ok ()) :=
    (transfer_iff (by decide)).mpr ⟨key "2",⟨lit "2",rfl,by decide +kernel⟩,.inl ⟨_,_,two,also⟩⟩
  exact .inl ⟨_,_,first,.inl ⟨_,_,second,rfl,rfl⟩⟩

theorem capture_abrupt
    (len : readLength δ r matched lengthKey h b (.ok 4))
    (one : readKey δ matched (key "1") b c (.ok .undefined))
    (keep : push δ a 1 .undefined c d (.ok ()))
    (two : readKey δ matched (key "2") d z (.error err)) :
    Runs δ h (splitCaptures r matched a 1 5) z (.error err) := by
  change run δ _ _ _ _
  rw [run_captures,captures]
  have first : transfer δ matched a 1 1 b d (.ok ()) :=
    (transfer_iff (by decide)).mpr ⟨key "1",⟨lit "1",rfl,by decide +kernel⟩,.inl ⟨_,_,one,keep⟩⟩
  have second : transfer δ matched a 2 2 d z (.error err) :=
    (transfer_iff (by decide)).mpr ⟨key "2",⟨lit "2",rfl,by decide +kernel⟩,.inr ⟨_,two,rfl⟩⟩
  exact .inl ⟨_,_,len,.inl ⟨_,_,first,.inr ⟨_,second,rfl⟩⟩⟩

private def longest : JSString :=
  ⟨List.replicate (2^53-1) 117, by rw [List.length_replicate]; decide⟩

theorem no_flags_result :
    ¬ ∃ f out, Runs δ h (sticky longest) f out := by
  change ¬ ∃ f out, run δ _ h f out
  rw [run_sticky,flags_overflow]
  simp only [longest,List.length_replicate,List.mem_replicate]
  exact ⟨fun pair => (by decide : (121 : Unit16) ≠ 117) pair.2,True.intro⟩

end Checks.RegExpSplitAudit

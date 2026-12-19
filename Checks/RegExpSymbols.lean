import Ecma262.Runtime.RegExpSymbols

namespace Checks.RegExpSymbols
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpSymbolFn
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2200

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ h' : Heap} {obj result fn : ObjectId}

theorem receiver_first (arg replacement limit : Value) :
    regExpMatch r .null arg = .raise .typeError ∧
    regExpMatchAll r .null arg = .raise .typeError ∧
    regExpReplace r .null arg replacement = .raise .typeError ∧
    regExpSearch r .null arg = .raise .typeError ∧
    regExpSplit r .null arg limit = .raise .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem template_before_flags (o : ObjectId) (s : SymbolId) :
    regExpReplace r (.object o) (.string JSString.empty) (.symbol s) = .raise .typeError := rfl

theorem sticky_unchanged (f : JSString) (has : f.val.contains 121 = true) :
    sticky f = .done f := by simp only [sticky,has,↓reduceIte]; rfl

theorem sticky_added (f : JSString) (has : f.val.contains 121 = false) :
    sticky f = buildString (f.val ++ [121]) := by simp only [sticky,has,Bool.false_eq_true,↓reduceIte]

theorem callback_groups (s matched group : JSString) (pos : Nat) :
    callbackArgs matched s pos [some group,none] .null =
      [.string matched,.string group,.undefined,.number (Number.ofInt pos),.string s,.null] := rfl

theorem callback_no_groups (s matched : JSString) (pos : Nat) :
    callbackArgs matched s pos [none] .undefined =
      [.string matched,.undefined,.number (Number.ofInt pos),.string s] := rfl

theorem template_null_groups (s matched text : JSString) (pos : Nat) :
    substitute r (.template text) matched s pos [] .null = .raise .typeError := rfl

theorem no_extra_suffix (s : JSString) (out : Output) (past : s.val.length ≤ out.next) :
    finish s out = .done (.string out.accumulated) := by simp [finish,past]; rfl

theorem nonempty_no_advance (s matched : JSString) (unicode : Bool) (ne : matched.val.isEmpty = false) :
    advanceEmpty r obj s unicode matched = .done () := by simp [advanceEmpty,ne]; rfl

def pair : JSString := ⟨[0xD840,0xDC00],by decide⟩

theorem empty_unicode_step
    (zero : Executes δ h (.invoke obj (.get (key "lastIndex") (.object obj))) h₁ (.ok (.number .zero)))
    (setTwo : Executes δ h₁ (.invoke obj (.set (key "lastIndex") (.number (Number.ofInt 2))
      (.object obj))) h' (.ok true)) :
    Runs δ h (advanceEmpty r obj pair true JSString.empty) h' (.ok ()) := by
  exact .step zero (.step setTwo .done)

theorem empty_code_unit_step
    (zero : Executes δ h (.invoke obj (.get (key "lastIndex") (.object obj))) h₁ (.ok (.number .zero)))
    (setOne : Executes δ h₁ (.invoke obj (.set (key "lastIndex") (.number (Number.ofInt 1))
      (.object obj))) h' (.ok true)) :
    Runs δ h (advanceEmpty r obj pair false JSString.empty) h' (.ok ()) := by
  refine .step zero ?_
  change Runs δ h₁ (setLastIndex obj (RegExp.advanceStringIndex pair (Number.ofInt 0).intForBits.toNat false)) h' _
  rw [show RegExp.advanceStringIndex pair (Number.ofInt 0).intForBits.toNat false = 1 from by decide +kernel]
  exact .step setOne .done

theorem iterator_allocated (s : JSString) (matcher : ObjectId) (global unicode : Bool)
    (fresh : h.objects obj = none) :
    let state : RegExpIterator := ⟨matcher,s,global,unicode,false⟩
    let cell : Cell := { base := Ordinary.create (some r.regExpStringIteratorProto),
                          regExpIterator := some state }
    Runs δ h (createRegExpStringIterator r matcher s global unicode) (h.set obj cell) (.ok obj) :=
  .step (.alloc fresh) .done

theorem iterator_requires_slot (c : Cell)
    (present : h.objects obj = some c) (absent : c.regExpIterator = none) :
    Runs δ h (regExpIteratorNext r (.object obj)) h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,absent]
  exact .done

theorem iterator_exhausted (c : Cell) (state : RegExpIterator)
    (present : h.objects obj = some c) (slot : c.regExpIterator = some {state with done := true})
    (created : Runs δ h (createIterResultObject r .undefined true) h' (.ok result)) :
    Runs δ h (regExpIteratorNext r (.object obj)) h' (.ok (.object result)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot,↓reduceIte]
  apply Runs.bind_normal created
  exact .done

theorem search_restores_negative_zero (s : JSString)
    (negative : Executes δ h (.invoke obj (.get (key "lastIndex") (.object obj))) h₁
      (.ok (.number .negZero)))
    (reset : Executes δ h₁ (.invoke obj (.set (key "lastIndex") (.number .zero) (.object obj))) h₂ (.ok true))
    (absent : Runs δ h₂ (regExpExec r obj s) h₃ (.ok none))
    (current : Executes δ h₃ (.invoke obj (.get (key "lastIndex") (.object obj))) h₄ (.ok (.number .zero)))
    (restore : Executes δ h₄ (.invoke obj (.set (key "lastIndex") (.number .negZero) (.object obj)))
      h' (.ok true)) :
    Runs δ h (regExpSearch r (.object obj) (.string s)) h' (.ok (.number Number.one.unaryMinus)) := by
  refine .step negative (.step reset ?_)
  apply Runs.bind_normal absent
  exact .step current (.step restore .done)

theorem search_abrupt_no_restore (s : JSString) (err : Abrupt)
    (previous : Executes δ h (.invoke obj (.get (key "lastIndex") (.object obj))) h₁ (.ok .null))
    (reset : Executes δ h₁ (.invoke obj (.set (key "lastIndex") (.number .zero) (.object obj))) h₂ (.ok true))
    (threw : Runs δ h₂ (regExpExec r obj s) h' (.error err)) :
    Runs δ h (regExpSearch r (.object obj) (.string s)) h' (.error err) := by
  refine .step previous (.step reset ?_)
  apply Runs.bind_abrupt threw

theorem match_all_copies_after_construction (s : JSString) (matcher iterator : ObjectId)
    (species : Executes δ h (.invoke obj (.get (key "constructor") (.object obj))) h₁ (.ok .undefined))
    (flagsRead : Executes δ h₁ (.invoke obj (.get (key "flags") (.object obj))) h₂ (.ok (.string (lit "gv"))))
    (built : Executes δ h₂ (.invoke r.regExpConstructor
      (.construct [.object obj,.string (lit "gv")] r.regExpConstructor)) h₃ (.ok matcher))
    (last : Executes δ h₃ (.invoke obj (.get (key "lastIndex") (.object obj))) h₄ (.ok (.number .negZero)))
    (copied : Executes δ h₄ (.invoke matcher (.set (key "lastIndex") (.number .zero) (.object matcher)))
      h' (.ok true)) (fresh : h'.objects iterator = none) :
    let state : RegExpIterator := ⟨matcher,s,true,true,false⟩
    let cell : Cell := {base := Ordinary.create (some r.regExpStringIteratorProto),
                        regExpIterator := some state}
    Runs δ h (regExpMatchAll r (.object obj) (.string s)) (h'.set iterator cell) (.ok (.object iterator)) := by
  refine .step species (.step flagsRead (.step built (.step last ?_)))
  have neg : interpret (toLength r.options (.number .negZero)) = .done Number.zero := by
    change Program.done (Number.ofInt ((Extended.finite Number.negZero.intForBits).clamp (2^53-1))) = _
    rw [show Number.ofInt ((Extended.finite Number.negZero.intForBits).clamp (2^53-1)) = Number.zero by decide +kernel]
  simp only [Program.bind,neg,Program.done,bind]
  exact .step copied (.step (.alloc fresh) .done)

theorem zero_limit_constructs_sticky (s : JSString) (splitter array : ObjectId)
    (species : Executes δ h (.invoke obj (.get (key "constructor") (.object obj))) h₁ (.ok .undefined))
    (flagsRead : Executes δ h₁ (.invoke obj (.get (key "flags") (.object obj))) h₂ (.ok (.string (lit "v"))))
    (built : Executes δ h₂ (.invoke r.regExpConstructor
      (.construct [.object obj,.string (lit "vy")] r.regExpConstructor)) h₃ (.ok splitter))
    (fresh : h₃.objects array = none) :
    Runs δ h (regExpSplit r (.object obj) (.string s) (.number .zero))
      (h₃.set array {base := arrayBase (some r.arrayProto) 0,flavor := .array}) (.ok (.object array)) := by
  refine .step species (.step flagsRead ?_)
  have flagsEq : (⟨(lit "v").val ++ [121],by decide⟩ : JSString) = lit "vy" := by decide +kernel
  refine .step (.string (by decide)) ?_
  rw [flagsEq]
  refine .step built (.step (.alloc fresh) ?_)
  exact .done

theorem nonglobal_next_uses_live_cell (s : JSString) (it resultObject : ObjectId)
    (before after : Cell) (present : h.objects it = some before)
    (state : before.regExpIterator = some ⟨obj,s,false,false,false⟩)
    (ran : Runs δ h (regExpExec r obj s) h₁ (.ok (some result))) (live : h₁.objects it = some after)
    (created : Runs δ (h₁.set it {after with regExpIterator := some ⟨obj,s,false,false,true⟩})
      (createIterResultObject r (.object result) false) h' (.ok resultObject)) :
    Runs δ h (regExpIteratorNext r (.object it)) h' (.ok (.object resultObject)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,state,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal ran
  refine .step (.read live) (.step (.write live) ?_)
  apply Runs.bind_normal created
  exact .done

theorem ignored_match_still_calls_replacer (matched s answer : JSString)
    (len : Executes δ h (.invoke result (.get lengthKey (.object result))) h₁ (.ok (.number .zero)))
    (got : Executes δ h₁ (.invoke result (.get (key "0") (.object result))) h₂ (.ok (.string matched)))
    (index : Executes δ h₂ (.invoke result (.get (key "index") (.object result))) h₃ (.ok (.number (.inf true))))
    (groups : Executes δ h₃ (.invoke result (.get (key "groups") (.object result))) h₄ (.ok .null))
    (called : Runs δ h₄ (call (.object fn) .undefined
      [.string matched,.number (Number.ofInt 0),.string s,.null]) h' (.ok (.string answer))) :
    Runs δ h (replaceResult r s (.callback (.object fn)) ⟨JSString.empty,1⟩ result)
      h' (.ok ⟨JSString.empty,1⟩) := by
  simp only [replaceResult,getCaptures,Std.Legacy.Range.forIn_eq_forIn_range']
  refine .step len (.step got (.step index (.step groups ?_)))
  apply Runs.bind_normal (p := substitute r (.callback (.object fn)) matched s 0 [] .null)
    (a := answer) (h' := h')
  · apply Runs.bind_normal called
    exact .done
  · exact .done

theorem nonglobal_match_preserves_result (s : JSString)
    (flagsRead : Executes δ h (.invoke obj (.get (key "flags") (.object obj))) h₁ (.ok (.string (lit "i"))))
    (ran : Runs δ h₁ (regExpExec r obj s) h' (.ok (some result))) :
    Runs δ h (regExpMatch r (.object obj) (.string s)) h' (.ok (.object result)) := by
  refine .step flagsRead ?_
  apply Runs.bind_normal ran
  exact .done

theorem global_no_match_is_null (s : JSString) (array : ObjectId)
    (flagsRead : Executes δ h (.invoke obj (.get (key "flags") (.object obj))) h₁ (.ok (.string (lit "g"))))
    (reset : Executes δ h₁ (.invoke obj (.set (key "lastIndex") (.number .zero) (.object obj))) h₂ (.ok true))
    (fresh : h₂.objects array = none)
    (ran : Runs δ (h₂.set array {base := arrayBase (some r.arrayProto) 0,flavor := .array})
      (regExpExec r obj s) h' (.ok none)) :
    Runs δ h (regExpMatch r (.object obj) (.string s)) h' (.ok .null) := by
  refine .step flagsRead (.step reset (.step (.alloc fresh) ?_))
  refine .loop (h' := h') (response := .ok .null) (.stop ?_) .done
  apply Runs.bind_normal ran
  exact .done

theorem no_match_split_advances (array : ObjectId) (unicode : Bool)
    (reset : Runs δ h (setLastIndex obj 0) h₁ (.ok ()))
    (ran : Runs δ h₁ (regExpExec r obj pair) h' (.ok none)) :
    Runs δ h (splitStep r obj array pair unicode 1 {}) h'
      (.ok (.inl ⟨0,RegExp.advanceStringIndex pair 0 unicode,0⟩)) := by
  apply Runs.bind_normal reset
  apply Runs.bind_normal ran
  exact .done

theorem split_limit_before_capture_read (array : ObjectId)
    (reset : Runs δ h (setLastIndex obj 0) h₁ (.ok ()))
    (ran : Runs δ h₁ (regExpExec r obj pair) h₂ (.ok (some result)))
    (index : Runs δ h₂ (readIndex r obj) h₃ (.ok Number.one))
    (put : Runs δ h₃ (RegExpSymbolFn.append array 0 (.string JSString.empty)) h' (.ok ())) :
    Runs δ h (splitStep r obj array pair true 1 {}) h' (.ok (.inr ())) := by
  apply Runs.bind_normal reset
  apply Runs.bind_normal ran
  apply Runs.bind_normal index
  apply Runs.bind_normal put
  exact .done

theorem replace_collects_before_replacer (s : JSString) (second : ObjectId) (h₅ : Heap)
    (reset : Executes δ h (.invoke obj (.set (key "lastIndex") (.number .zero) (.object obj))) h₁ (.ok true))
    (first : Runs δ h₁ (regExpExec r obj s) h₂ (.ok (some result)))
    (firstText : Runs δ h₂ (matchedString r result) h₃ (.ok (lit "a")))
    (next : Runs δ h₃ (regExpExec r obj s) h₄ (.ok (some second)))
    (nextText : Runs δ h₄ (matchedString r second) h₅ (.ok (lit "b")))
    (ended : Runs δ h₅ (regExpExec r obj s) h' (.ok none)) :
    Runs δ h (collect r obj s true true) h' (.ok [result,second]) := by
  refine .step reset ?_
  refine .loop (h' := h') (response := .ok [result,second]) ?_ .done
  refine .more (h' := h₃) (next := [result]) ?_ ?_
  · apply Runs.bind_normal first
    apply Runs.bind_normal firstText
    exact .done
  refine .more (h' := h₅) (next := [second,result]) ?_ (.stop ?_)
  · apply Runs.bind_normal next
    apply Runs.bind_normal nextText
    exact .done
  · apply Runs.bind_normal ended
    exact .done

theorem split_keeps_raw_capture (array : ObjectId) (v : Value) (k : JSString)
    (length : Runs δ h (lengthOfArrayLike r result) h₁ (.ok 3))
    (formatted : Number.ToString (Number.ofInt 1) decimal k)
    (got : Executes δ h₁ (.invoke result (.get (.str k) (.object result))) h₂ (.ok v))
    (put : Runs δ h₂ (RegExpSymbolFn.append array 1 v) h' (.ok ())) :
    Runs δ h (splitCaptures r result array 1 2) h' (.ok 2) := by
  simp only [splitCaptures,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal length
  refine .step (.format formatted) (.step got ?_)
  simp only [bind,Program.bind,Program.bind_assoc]
  apply Runs.bind_normal put
  exact .done

end Checks.RegExpSymbols

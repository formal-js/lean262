import Ecma262.Runtime.JSONAudit

namespace Checks.JSONAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSONAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {root obj ctx result err pop : ObjectId}

theorem source_context (json : Installed r h) (arrays : ArrayReady r h)
    (free : h.objects root = none) (space : h.objects ctx = none) (room : h.objects result = none)
    (diff : ctx ≠ root) (sep : result ≠ root) (ne : result ≠ ctx) :
    let text := lit " \n-0.00e+4\t"
    ∃ last cell, Public (ecmaDispatch r) r h .parse [.string text,.object r.arrayConstructor]
      last (.ok (.object result)) ∧
      last.objects result = some cell ∧
      StandardConstructors.Array.Contents r.arrayProto 3
        [.string JSString.empty,.number .negZero,.object ctx] cell ∧
      Runs (ecmaDispatch r) last (get ctx (key "source")) last (.ok (.string (lit "-0.00e+4"))) := by
  intro text
  have doc : Parser.document r.options.roundUp text = some (.atom (lit "-0.00e+4") (.number .negZero)) := rfl
  obtain ⟨_,last,cell,go,live,items,_,get⟩ := json.captured arrays doc free space room diff sep ne
  exact ⟨last,cell,go,live,items,get⟩

def isolated : JSString := ⟨[0xd800,0x20,0xde00,0xd83d,0xde00],by decide⟩
def emitted : JSString :=
  ⟨[34,92,117,100,56,48,48,32,92,117,100,101,48,48,0xd83d,0xde00,34],by decide⟩

theorem surrogates (json : Installed r h) (fresh : h.objects root = none) :
    let next := afterWrap h r root (.string isolated)
    UTF16.wellFormed emitted = true ∧
    Public (ecmaDispatch r) r h .stringify [.string isolated] next (.ok (.string emitted)) ∧
    Public (ecmaDispatch r) r next .parse [.string emitted] next (.ok (.string isolated)) :=
  json.string_roundtrip (s := isolated) fresh (by decide +kernel)

theorem unrounded_raw (json : Installed r h) (fresh : h.objects obj = none)
    (space : h.objects root = none) (different : root ≠ obj) :
    let text := lit "9007199254740993"
    let next := Raw.after h obj text
    Public (ecmaDispatch r) r h .rawJSON [.string text] next (.ok (.object obj)) ∧
    next.objects obj = some (Raw.frozen text) ∧
    Public (ecmaDispatch r) r next .isRawJSON [.object obj] next (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r next .stringify [.object obj]
      (afterWrap next r root (.object obj)) (.ok (.string text)) :=
  json.raw_preserved (s := lit "9007199254740993")
    ((Grammar.JSONText.raw_exact _).mp (by decide +kernel)) fresh space different

theorem whitespace_policy (json : Installed r h) (free : h.objects err = none) :
    let text := lit " true"
    Public (ecmaDispatch r) r h .parse [.string text] h (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r h .rawJSON [.string text]
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object err))) := by
  intro text
  refine ⟨json.primitive (source := lit "true") rfl,json.raw_invalid free ?_⟩
  intro valid
  exact (by decide +kernel : rawToken (lit " true").val ≠ true) ((Grammar.JSONText.raw_exact _).mpr valid)

theorem invalid_before_reviver (json : Installed r h) (free : h.objects err = none)
    (reviver : Value) :
    Public (ecmaDispatch r) r h .parse [.string (lit "[null,]"),reviver]
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object err))) := by
  apply json.invalid free
  intro valid
  obtain ⟨_,doc⟩ := (Grammar.JSONText.exact r.options.roundUp _).mpr valid
  have bad : Parser.document r.options.roundUp (lit "[null,]") = none := rfl
  rw [bad] at doc
  contradiction

theorem cycle_and_replacement (json : Installed r h)
    (live : h.objects obj = some (cyclic obj)) (fresh : h.objects root = none)
    (space : h.objects err = none) (diff : err ≠ root) :
    let next := afterWrap h r root (.object obj)
    Public (ecmaDispatch r) r h .stringify [.object obj]
      (next.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) ∧
    ∃ fn, Link r h .isRawJSON fn ∧
      Public (ecmaDispatch r) r h .stringify [.object obj,.object fn] next (.ok (.string (lit "false"))) := by
  obtain ⟨fn,link⟩ := json.methods .isRawJSON
  exact ⟨json.circular live fresh space diff,fn,link,json.suppressed link live fresh⟩

theorem changed_before_replacer (json : Installed r h) (method : ReflectAudit.Order.Pop r h pop)
    (objHere : h.objects obj = some (ReflectAudit.plain (hooked pop))) (fresh : h.objects root = none) :
    ∃ fn last, Link r h .isRawJSON fn ∧
      Public (ecmaDispatch r) r h .stringify [.object obj,.object fn]
        last (.ok (.string (lit "false"))) ∧ h.objects obj ≠ last.objects obj := by
  obtain ⟨fn,link⟩ := json.methods .isRawJSON
  obtain ⟨run,mark⟩ := json.toJSON_first link method objHere fresh
  refine ⟨fn,_,link,run,?_⟩
  intro unchanged
  unfold StandardObjects.own at mark
  rw [← unchanged,objHere] at mark
  contradiction

theorem no_source_after_change (found : h.objects obj =
    some (field r (key "x") (.number .zero))) (space : h.objects ctx = none) :
    let original := rootRecord (lit "-0") (.number .negZero)
    let last := h.set ctx (empty r)
    Runs (ecmaDispatch r) h (Revive.visit r obj (lit "x") (some original)) last
      (.ok (.walk ⟨obj,lit "x",.number .zero,ctx⟩ .leaf)) ∧
    StandardObjects.own last ctx (key "source") = none :=
  changed (getField found) space (by decide) _ (by decide +kernel)

theorem nonconfigurable (found : h.objects obj = some (ReflectAudit.lock (key "x") .null)) :
    Runs (ecmaDispatch r) h (Revive.applyResult obj (lit "x") .undefined) h (.ok ()) ∧
    Runs (ecmaDispatch r) h (Revive.applyResult obj (lit "x") (.boolean true)) h (.ok ()) :=
  ⟨locked found _,locked found _⟩



namespace Selection
open JSON.Serialization JSON.Recursion
open WeakConstructors (enter)

/-- The property list selects a nonenumerable member first and suppresses
the duplicate name and the unlisted cycle. -/
def target (o : ObjectId) : Cell :=
  {base := (((Ordinary.create none).put (key "a") ⟨.data (.boolean false) true,true,true⟩).put
    (key "b") ⟨.data .null true,false,true⟩).put (key "self") ⟨.data (.object o) true,true,true⟩}

def keys : Cell :=
  {base := (((arrayBase none 3).put (key "0") ⟨.data (.string (lit "b")) true,true,true⟩).put
    (key "1") ⟨.data (.string (lit "a")) true,true,true⟩).put
    (key "2") ⟨.data (.string (lit "b")) true,true,true⟩,flavor := .array}

def record : SerializationRecord := {propertyList := some [lit "b",lit "a"]}

private theorem index (r : Realm) {i : Nat} {s : JSString} (small : i < 2^32 - 1)
    (spelling : Ordinary.arrayIndex (.str s) = some i) :
    Runs (ecmaDispatch r) h (indexKey i) h (.ok (.str s)) := by
  obtain ⟨_,idx,render⟩ := TemplateAudit.key_at (ecmaDispatch r) h small
  cases ArrayInstances.index_unique idx spelling
  exact render.run

private theorem selected (r : Realm) (arr : h.objects ctx = some keys) :
    Runs (ecmaDispatch r) h (replacerRecord r (.object ctx)) h (.ok record) := by
  apply And.left (b := record.propertyList.isSome = true)
  apply (Replacer.array_iff ctx record).mpr
  have length : Runs (ecmaDispatch r) h (get ctx lengthKey) h (.ok (.number (Number.ofInt 3))) := by
    refine .step (.invoke arr (body := ordinaryGet ctx lengthKey (.object ctx)) rfl ?_) .done
    exact .step (.invoke arr (body := .done (keys.base.own lengthKey)) rfl .done) .done
  have count : Runs (ecmaDispatch r) h (lengthOfArrayLike r ctx) h (.ok 3) := by
    apply Runs.bind_normal length
    let n := Number.ofInt 3
    change Runs _ h (.done (Number.ofInt ((Extended.finite n.intForBits).clamp (2^53 - 1))).intForBits.toNat)
      h (.ok 3)
    have three : (Number.ofInt ((Extended.finite n.intForBits).clamp (2^53 - 1))).intForBits.toNat = 3 :=
      by unfold n; decide +kernel
    rw [three]; exact .done
  refine ⟨h,h,h,3,.step (.read arr) .done,.step (.invoke arr (body := .done true) rfl .done) .done,count,?_⟩
  have item (i k : JSString) (yes : keys.base.own (.str i) =
      some ⟨.data (.string k) true,true,true⟩) :
      Runs (ecmaDispatch r) h (get ctx (.str i)) h (.ok (.string k)) := by
    refine .step (.invoke arr (body := ordinaryGet ctx (.str i) (.object ctx)) rfl ?_) .done
    refine .step (.invoke arr (body := .done (keys.base.own (.str i))) rfl .done) ?_
    rw [yes]
    exact .done
  change Replacer.Scan _ _ _ _ [0,1,2] _ _ _
  exact .next (index r (by decide) (show Ordinary.arrayIndex (key "0") = some 0 by decide +kernel)) (item (lit "0") (lit "b") rfl) .done
    (.next (index r (by decide) (show Ordinary.arrayIndex (key "1") = some 1 by decide +kernel)) (item (lit "1") (lit "a") rfl) .done
      (.next (index r (by decide) (show Ordinary.arrayIndex (key "2") = some 2 by decide +kernel)) (item (lit "2") (lit "b") rfl) .done .finish))


def frame (obj : ObjectId) (names entries : List JSString) : Frame :=
  ⟨{record with stack := [obj]},obj,JSString.empty,.object names,entries⟩

private theorem beginObject (r : Realm) (objLive : h.objects obj = some (target obj))
    (getRoot : Runs (ecmaDispatch r) h (get root (.str JSString.empty)) h (.ok (.object obj))) :
    Runs (ecmaDispatch r) h (visitProperty r record JSString.empty root) h
      (.ok (.next (frame obj [lit "b",lit "a"] []))) := by
  have toJSON : Runs (ecmaDispatch r) h (Effects.applyToJSON r JSString.empty (.object obj)) h (.ok (.object obj)) := by
    refine .step (response := .ok .undefined) (h' := h)
      (.invoke objLive (body := ordinaryGet obj (key "toJSON") (.object obj)) rfl ?_) .done
    exact .step (.invoke objLive (body := .done none) rfl .done)
      (.step (.invoke objLive (body := .done none) rfl .done) .done)
  have first : Runs (ecmaDispatch r) h (transformed r record JSString.empty root) h (.ok (.object obj)) :=
    Effects.transformed_iff.mpr (.inr ⟨_,_,getRoot,.inr ⟨_,_,toJSON,.done⟩⟩)
  have start : Runs (ecmaDispatch r) h (enterObject r record obj) h
      (.ok (frame obj [lit "b",lit "a"] [])) :=
    Effects.object_iff.mpr ⟨{record with stack := [obj]},[lit "b",lit "a"],
      ⟨by simp [record],rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  apply Runs.bind_normal first
  apply Runs.bind_normal (p := read obj) (.step (.read objLive) .done)
  apply Runs.bind_normal (p := isCallable (.object obj)) (a := false) (.step (.read objLive) .done)
  apply Runs.bind_normal (p := isArray (.object obj)) (a := false)
    (.step (.invoke objLive (body := .done false) rfl .done) .done)
  exact .bind_normal start .done

private theorem member (r : Realm) (live : h.objects obj = some (target obj))
    (name text : JSString) (v : Value)
    (own : (target obj).base.own (.str name) = some ⟨.data v true,en,true⟩)
    (primitive : v = .null ∧ text = lit "null" ∨ v = .boolean false ∧ text = lit "false") :
    Eval (ecmaDispatch r) r h (.visit {record with stack := [obj]} name obj)
      h (.ok (some text)) := by
  have get : Runs (ecmaDispatch r) h (Runtime.get obj (.str name)) h (.ok v) := by
    refine .step (.invoke live (body := ordinaryGet obj (.str name) (.object obj)) rfl ?_) .done
    refine .step (.invoke live (body := .done ((target obj).base.own (.str name))) rfl .done) ?_
    rw [own]
    exact .done
  refine .go (b := .deliver (some text)) ?_ (.answer .done)
  apply Runs.bind_normal (p := visitProperty r _ _ _) (a := .deliver (some text)) (h' := h) _ .done
  apply Runs.bind_normal (p := transformed r {record with stack := [obj]} name obj) (a := v) (h' := h)
  · rw [Effects.transformed_eq]
    rcases primitive with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .bind_normal get .done
  · rcases primitive with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .done

theorem first_occurrence (json : Installed r h)
    (fresh : h.objects root = none) (live : h.objects obj = some (target obj))
    (arr : h.objects ctx = some keys) :
    Public (ecmaDispatch r) r h .stringify [.object obj,.object ctx]
      (afterWrap h r root (.object obj)) (.ok (.string (lit "{\"b\":null,\"a\":false}"))) := by
  refine json.ok ?_ rfl
  intro method
  let active := enter h r method
  let state := afterWrap active r root (.object obj)
  have ne : obj ≠ root := by rintro rfl; rw [fresh] at live; contradiction
  have seen : state.objects obj = some (target obj) := by
    simp only [state,afterWrap,Heap.get_other _ _ _ _ ne]; exact live
  have got : Runs (ecmaDispatch r) state (get root (.str JSString.empty)) state (.ok (.object obj)) :=
    getField (r := r) (Heap.get_set ..)
  have pre : Runs (ecmaDispatch r) active (prepare r (.object obj) (.object ctx) .undefined)
      state (.ok (record,root)) :=
    prepare_iff.mpr ⟨active,active,active.set root (empty r),record,JSString.empty,selected r arr,.done,
      .step (.alloc fresh) .done,putField (Heap.get_set ..) _ _,rfl⟩
  let text := lit "{\"b\":null,\"a\":false}"
  let b := lit "\"b\":null"
  let a := lit "\"a\":false"
  apply stringify_iff.mpr
  refine .inr ⟨_,_,_,.ok (some text),pre,?_,rfl⟩
  refine .go (b := .next (frame obj [lit "b",lit "a"] []))
    (.bind_normal (beginObject r seen got) .done) ?_
  refine .descend (p := ⟨frame obj [lit "a"] [],lit "b"⟩)
    (frame := frame obj [lit "a"] [b]) (nextHeap := state) .done
    (member r seen (lit "b") (lit "null") .null (en := false) rfl (.inl ⟨rfl,rfl⟩))
    (Formatting.append_iff.mpr ⟨rfl,b,rfl,rfl⟩) ?_
  refine .descend (p := ⟨frame obj [] [b],lit "a"⟩)
    (frame := frame obj [] [a,b]) (nextHeap := state) .done
    (member r seen (lit "a") (lit "false") (.boolean false) (en := true) rfl (.inr ⟨rfl,rfl⟩))
    (Formatting.append_iff.mpr ⟨rfl,a,rfl,rfl⟩) ?_
  refine .go (b := .deliver (some text)) ?_ (.answer .done)
  exact .bind_normal (p := buildString (frameUnits (frame obj [] [a,b]))) (a := text)
    (Quote.build_iff.mpr ⟨rfl,text.property,rfl⟩) .done

end Selection
end Checks.JSONAudit

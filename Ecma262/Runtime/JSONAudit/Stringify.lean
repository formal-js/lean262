module

public import Ecma262.Runtime.JSONAudit.Reviver

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}

open JSON.Serialization JSON.Recursion

theorem Installed.primitive (installed : Installed r h)
    (doc : Parser.document r.options.roundUp s = some (.atom source value)) :
    Public (ecmaDispatch r) r h .parse [.string s] h (.ok value) := by
  apply installed.ok _ rfl
  intro fn
  have parsed : parseJSON r s = .done ⟨.atom source value,value⟩ := by rw [parseJSON,doc]; rfl
  change Runs _ _ (JSON.parse r (.string s) .undefined) _ _
  unfold JSON.parse
  apply Runs.bind_normal (a := s) (h' := enter h r fn)
    (show Runs _ (enter h r fn) (interpret (toJSString r.options (.string s))) (enter h r fn) (.ok s) from .done)
  rw [parsed]
  exact .done

theorem prepared (fresh : h.objects root = none) (value : Value) :
    Runs (ecmaDispatch r) h (prepare r value .undefined .undefined)
      (afterWrap h r root value) (.ok ({},root)) := by
  apply prepare_iff.mpr
  exact ⟨h,h,h.set root (empty r),{},JSString.empty,.done,.done,.step (.alloc fresh) .done,
    putField (Heap.get_set ..) _ _,rfl⟩

theorem Installed.string (installed : Installed r h) (fresh : h.objects root = none)
    (spell : source.val = quotedUnits s) :
    Public (ecmaDispatch r) r h .stringify [.string s] (afterWrap h r root (.string s))
      (.ok (.string source)) := by
  refine installed.ok ?_ rfl
  intro fn
  let active := enter h r fn
  let state := afterWrap active r root (.string s)
  have got : Runs (ecmaDispatch r) state (get root (.str JSString.empty)) state (.ok (.string s)) :=
    getField (r := r) (Heap.get_set ..)
  have quote : Runs (ecmaDispatch r) state (quoteJSONString s) state (.ok source) :=
    Quote.runs_iff.mpr ⟨rfl,spell⟩
  have visit : Runs (ecmaDispatch r) state (visitProperty r {} JSString.empty root) state
      (.ok (.deliver (some source))) := by
    apply Runs.bind_normal (p := transformed r {} JSString.empty root) (a := .string s) (h' := state)
    · rw [Effects.transformed_eq]
      exact .bind_normal got .done
    · exact .bind_normal quote .done
  apply stringify_iff.mpr
  exact .inr ⟨state,{},root,.ok (some source),prepared (h := active) fresh _,
    .go (b := .deliver (some source)) (.bind_normal visit .done) (.answer .done),rfl⟩

/-- No well-formedness precondition on the input. In particular this
covers isolated surrogate code units, encoded using Unicode escapes.
The bound is precisely the ECMAScript String bound on the result. -/
theorem Installed.string_roundtrip (installed : Installed r h)
    (fresh : h.objects root = none) (bound : (quotedUnits s).length < 2^53) :
    let next := afterWrap h r root (.string s)
    let text : JSString := ⟨quotedUnits s,bound⟩
    UTF16.wellFormed text = true ∧
    Public (ecmaDispatch r) r h .stringify [.string s] next (.ok (.string text)) ∧
    Public (ecmaDispatch r) r next .parse [.string text] next (.ok (.string s)) := by
  intro next text
  have more : Installed r next := installed.after (by
    intro i seen
    have diff : i ≠ root := by rintro rfl; contradiction
    simp only [next,afterWrap,Heap.get_other _ _ _ _ diff])
  exact ⟨Quote.well_formed s,installed.string fresh rfl,more.primitive (Quote.roundtrip _ _ _ rfl)⟩

def cyclic (o : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (key "self") ⟨.data (.object o) true,true,true⟩}

private theorem unchanged (live : h.objects o = some (cyclic o)) :
    Runs (ecmaDispatch r) h (Effects.applyToJSON r k (.object o)) h (.ok (.object o)) := by
  refine .step (response := .ok .undefined) (h' := h)
    (.invoke live (body := ordinaryGet o (key "toJSON") (.object o)) rfl ?_) .done
  exact .step (.invoke live (body := .done none) rfl .done)
    (.step (.invoke live (body := .done none) rfl .done) .done)

private theorem enumerate (live : h.objects o = some (cyclic o)) :
    Runs (ecmaDispatch r) h (enumerableOwnProperties r o .key) h (.ok [.string (lit "self")]) := by
  have keys : (cyclic o).base.ownPropertyKeys = [key "self"] := by
    simp [cyclic,Ordinary.ownPropertyKeys,Ordinary.create,Ordinary.put,key,
      show Ordinary.arrayIndex (.str (lit "self")) = none by decide +kernel]
  refine .step (.invoke live (body := .done [key "self"]) ?_ .done) ?_
  · change some (Program.done (cyclic o).base.ownPropertyKeys) = _
    rw [keys]
  exact .step (.invoke live (body := .done ((cyclic o).base.own (key "self"))) rfl .done) .done

private theorem recurse (live : h.objects o = some (cyclic o)) (fresh : h.objects root = none) :
    Runs (ecmaDispatch r) h (stringify r (.object o) .undefined .undefined)
      (afterWrap h r root (.object o)) (.error (.fault .typeError)) := by
  let state := afterWrap h r root (.object o)
  let inner : SerializationRecord := {stack := [o]}
  let frame : Frame := ⟨inner,o,JSString.empty,.object [lit "self"],[]⟩
  have ne : o ≠ root := by rintro rfl; rw [fresh] at live; contradiction
  have seen : state.objects o = some (cyclic o) := by
    simp only [state,afterWrap,Heap.get_other _ _ _ _ ne,live]
  have got : Runs (ecmaDispatch r) state (get root (.str JSString.empty)) state (.ok (.object o)) :=
    getField (r := r) (Heap.get_set ..)
  have openFrame : Runs (ecmaDispatch r) state (enterObject r {} o) state (.ok frame) :=
    Effects.object_iff.mpr ⟨inner,[lit "self"],⟨by simp,rfl,rfl,rfl,rfl,rfl⟩,enumerate seen,rfl⟩
  have notFunction : Runs (ecmaDispatch r) state (isCallable (.object o)) state (.ok false) :=
    .step (.read seen) .done
  have object : Runs (ecmaDispatch r) state (isArray (.object o)) state (.ok false) :=
    .step (.invoke seen (body := .done false) rfl .done) .done
  have first : Runs (ecmaDispatch r) state (transformed r {} JSString.empty root) state (.ok (.object o)) :=
    Effects.transformed_iff.mpr (.inr ⟨_,_,got,.inr ⟨_,_,unchanged seen,.done⟩⟩)
  have visit : Runs (ecmaDispatch r) state (visitProperty r {} JSString.empty root) state
      (.ok (.next frame)) := by
    apply Runs.bind_normal first
    apply Runs.bind_normal (p := read o) (.step (.read seen) .done)
    apply Runs.bind_normal notFunction
    apply Runs.bind_normal object
    exact .bind_normal openFrame .done
  have self : Runs (ecmaDispatch r) state (get o (key "self")) state (.ok (.object o)) := by
    refine .step (.invoke seen (body := ordinaryGet o (key "self") (.object o)) rfl ?_) .done
    exact .step (.invoke seen (body := .done ((cyclic o).base.own (key "self"))) rfl .done) .done
  have next : Runs (ecmaDispatch r) state (transformed r inner (lit "self") o) state (.ok (.object o)) :=
    Effects.transformed_iff.mpr (.inr ⟨_,_,self,.inr ⟨_,_,unchanged seen,.done⟩⟩)
  have fail := Effects.cycle next seen rfl .done notFunction object (.head _)
  apply stringify_iff.mpr
  refine .inr ⟨state,{},root,.error (.fault .typeError),prepared fresh _,?_,rfl⟩
  refine .go (b := .next frame) (.bind_normal visit .done) ?_
  exact .childError (p := ⟨{frame with remaining := .object []},lit "self"⟩)
    .done (run_iff.mp fail)

/-- On the real public call the TypeError is allocated *after* the
wrapper. Before that allocation the self reference is still intact. -/
theorem Installed.circular (installed : Installed r h)
    (live : h.objects o = some (cyclic o)) (fresh : h.objects root = none)
    (space : h.objects err = none) (different : err ≠ root) :
    Public (ecmaDispatch r) r h .stringify [.object o]
      ((afterWrap h r root (.object o)).set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  obtain ⟨fn,lookup,link⟩ := installed.lookup (initial := r) (opts := {})
    (host := {}) (policy := none) .stringify
  let next := afterWrap (enter h r fn) r root (.object o)
  have available : next.objects err = none := by
    simp only [next,afterWrap,Heap.get_other _ _ _ _ different]
    exact space
  exact ⟨fn,lookup,link.observed_iff.mpr
    ⟨next,_,.fault .typeError,recurse (h := enter h r fn) live fresh,⟨err,available,rfl,rfl⟩,rfl⟩⟩

/-- Borrow isRawJSON as a replacer. Its first argument is the String
key, so its result is false even if the input value is itself raw.
Any effects of toJSON are retained. -/
theorem falseReplacer (entry : Link r h .isRawJSON fn) (fresh : h.objects root = none)
    (effect : Runs (ecmaDispatch r) (afterWrap h r root value)
      (Effects.applyToJSON r JSString.empty value) final (.ok converted))
    (same : final.objects fn = h.objects fn) :
    Runs (ecmaDispatch r) h (stringify r value (.object fn) .undefined) final
      (.ok (.string (lit "false"))) := by
  let state : SerializationRecord := {replacer := some fn}
  let next := afterWrap h r root value
  obtain ⟨c,found,_,_,yes,_⟩ := entry.2.live
  have replacer : Runs (ecmaDispatch r) h (replacerRecord r (.object fn)) h (.ok state) := by
    refine .step (.read found) ?_
    simp only [Program.bind,yes]
    exact .done
  have prep : Runs (ecmaDispatch r) h (prepare r value (.object fn) .undefined) next (.ok (state,root)) :=
    prepare_iff.mpr ⟨h,h,h.set root (empty r),state,JSString.empty,replacer,.done,.step (.alloc fresh) .done,
      putField (Heap.get_set ..) _ _,rfl⟩
  have got : Runs (ecmaDispatch r) next (get root (.str JSString.empty)) next (.ok value) :=
    getField (r := r) (Heap.get_set ..)
  have changed : Runs (ecmaDispatch r) final
      (call (.object fn) (.object root) [.string JSString.empty,converted]) final (.ok (.boolean false)) := by
    apply (entry.2.after same).call_iff.mpr
    exact withContext_restores _ final (enter final r fn) _ _ _ (Runs.expose_normal r .done)
  have replaced := Effects.replaced (s := state) got effect rfl changed
  have visit : Runs (ecmaDispatch r) next (visitProperty r state JSString.empty root)
      final (.ok (.deliver (some (lit "false")))) := .bind_normal replaced .done
  apply stringify_iff.mpr
  exact .inr ⟨next,state,root,.ok (some (lit "false")),prep,
    .go (b := .deliver (some (lit "false"))) (.bind_normal visit .done) (.answer .done),rfl⟩

theorem Installed.suppressed (installed : Installed r h) (entry : Link r h .isRawJSON fn)
    (live : h.objects o = some (cyclic o)) (fresh : h.objects root = none) :
    Public (ecmaDispatch r) r h .stringify [.object o,.object fn]
      (afterWrap h r root (.object o)) (.ok (.string (lit "false"))) := by
  refine installed.ok ?_ rfl
  intro method
  have ne : o ≠ root := by rintro rfl; rw [fresh] at live; contradiction
  have dist := entry.2.fresh_ne fresh
  have atCall : Link r (enter h r method) .isRawJSON fn := ⟨entry.1,entry.2.after rfl⟩
  apply falseReplacer atCall fresh (converted := .object o)
  · apply unchanged
    simp only [afterWrap,Heap.get_other _ _ _ _ ne]
    exact live
  · change (afterWrap h r root (.object o)).objects fn = h.objects fn
    simp only [afterWrap,Heap.get_other _ _ _ _ dist]

end Ecma262.Runtime.JSONAudit

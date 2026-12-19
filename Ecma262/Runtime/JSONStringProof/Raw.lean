module

public import Ecma262.Runtime.JSONStringProof.Quote

@[expose] public section

namespace Ecma262.Runtime.JSON.Raw
open Grammar.JSONText

def PrimitiveValue : Value → Prop
  | .string _ | .number _ | .boolean _ | .null => True
  | _ => False

theorem parse_primitive (r : Realm) (s : JSString) (valid : rawToken s.val = true) :
    ∃ v, PrimitiveValue v ∧ Parser.document r.options.roundUp s = some (.atom s v) ∧
      parseJSON r s = .done ⟨.atom s v,v⟩ := by
  suffices ∃ v, PrimitiveValue v ∧ Scan r.options.roundUp s.val [.literal s v] by
    obtain ⟨v,kind,scan⟩ := this
    have doc := (document_tree _ _ _).mpr ⟨_,scan,.literal⟩
    exact ⟨v,kind,doc,by rw [parseJSON,doc]; rfl⟩
  rcases ((raw_primitive _).mp valid).2 with word | ⟨tail,us,spell,body⟩
  · obtain ⟨t,v,e,bare⟩ := word.elaborate r.options.roundUp s.property
    have same : s = t := Subtype.ext e
    subst t
    refine ⟨v,by cases bare <;> trivial,?_⟩
    simpa only [List.append_nil] using Scan.bare bare (xs := []) (by simp [Delimited]) .nil
  · have bound := s.property
    rw [spell,List.length_cons] at bound
    have small := body.bound
    let t : JSString := ⟨us,by omega⟩
    refine ⟨.string t,trivial,?_⟩
    rw [spell]
    simpa only [List.append_nil] using
      Scan.string (s := t) (choice := r.options.roundUp) body spell .nil

def blank : Cell := {base := Ordinary.create none,isRawJSON := true}

def filled (s : JSString) : Cell :=
  {blank with base := blank.base.put (key "rawJSON") ⟨.data (.string s) true,true,true⟩}

def prevented (s : JSString) : Cell :=
  {filled s with base := (filled s).base.preventExtensions}

def frozen (s : JSString) : Cell :=
  {prevented s with
    base := (prevented s).base.put (key "rawJSON") ⟨.data (.string s) false,true,false⟩}

def create (s : JSString) : Program Value := do
  let obj ← alloc blank
  createDataPropertyOrThrow obj (key "rawJSON") (.string s)
  let _ ← setIntegrityLevel obj .frozen
  return .object obj

/-- The endpoint tests precede ParseJSON. Dropping its result in the
primitive case preserves every effect, even for observable ToString. -/
theorem raw_eq (r : Realm) (text : Value) [dec : ∀ s, Decidable (Ends s)] :
    rawJSON r text = (do
      let s ← interpret (toJSString r.options text)
      if Ends s.val then
        let _ ← parseJSON r s
        create s
      else .raise .syntaxError) := by
  unfold rawJSON
  apply congrArg (Program.bind (interpret (toJSString r.options text)))
  funext s
  by_cases ok : rawToken s.val = true
  · obtain ⟨_,_,_,parsed⟩ := parse_primitive r s ok
    have ends := ((raw_exact _).mp ok).1
    simp only [ok,ends,ite_true,parsed]
    rfl
  · by_cases ends : Ends s.val
    · have rejected : ¬ Text (UTF16.stringToCodePoints s) := by
        rw [text_encoding]
        exact fun h => ok ((raw_exact _).mpr ⟨ends,h⟩)
      simp only [ok,ends,ite_true,invalid_throws r s rejected]
      rfl
    · simp only [ok,ends,ite_false]
      rfl

def after (h : Heap) (o : ObjectId) (s : JSString) : Heap :=
  (((h.set o blank).set o (filled s)).set o (prevented s)).set o (frozen s)

theorem raw_keys (c : Cell) (ord : c.base.order = [key "rawJSON"]) :
    c.base.ownPropertyKeys = [key "rawJSON"] := by
  unfold Ordinary.ownPropertyKeys
  rw [ord]
  unfold key
  simp only [List.filterMap_cons,List.filter_cons]
  cases Ordinary.arrayIndex (.str (lit "rawJSON")) <;> simp

theorem frozen_shape (s : JSString) :
    (frozen s).isRawJSON = true ∧ (frozen s).base.prototype = none ∧
    (frozen s).base.extensible = false ∧ (frozen s).base.ownPropertyKeys = [key "rawJSON"] ∧
    (frozen s).base.own (key "rawJSON") = some ⟨.data (.string s) false,true,false⟩ :=
  ⟨rfl,rfl,rfl,raw_keys _ rfl,rfl⟩

theorem allocate (r : Realm) (h : Heap) (o : ObjectId) (s : JSString)
    (fresh : h.objects o = none) :
    Runs (objectDispatch r) h (create s) (after h o s) (.ok (.object o)) := by
  let h₁ := h.set o blank
  let h₂ := h₁.set o (filled s)
  let h₃ := h₂.set o (prevented s)
  have a : h₁.objects o = some blank := Heap.get_set _ _ _
  have b : h₂.objects o = some (filled s) := Heap.get_set _ _ _
  have c : h₃.objects o = some (prevented s) := Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke a (body := saveChange o blank (true,(filled s).base)) rfl
    (.step (.write a) .done)) ?_
  refine .step (.invoke b (body := saveChange o (filled s) (true,(prevented s).base)) rfl
    (.step (.write b) .done)) ?_
  have keys : (objectDispatch r).body h₃.contexts o (prevented s) .ownKeys =
      some (.done [key "rawJSON"]) := by
    change some (Program.done (prevented s).base.ownPropertyKeys) = _
    rw [raw_keys _ rfl]
  refine .step (.invoke c keys .done) ?_
  refine .step (.invoke c (body := .done (some ⟨.data (.string s) true,true,true⟩)) rfl .done) ?_
  exact .step (.invoke c (body := saveChange o (prevented s) (true,(frozen s).base)) rfl
    (.step (.write c) .done)) .done

theorem success (r : Realm) (h : Heap) (o : ObjectId) (s : JSString)
    (fresh : h.objects o = none) (valid : rawToken s.val = true) :
    Runs (objectDispatch r) h (rawJSON r (.string s)) (after h o s) (.ok (.object o)) ∧
    Runs (objectDispatch r) (after h o s) (isRawJSON (.object o)) (after h o s)
      (.ok (.boolean true)) := by
  refine ⟨?_,.step (.read (Heap.get_set _ _ _)) .done⟩
  change Runs _ _ (do
    unless rawToken s.val do return ← .raise .syntaxError
    create s) _ _
  rw [valid]
  exact allocate r h o s fresh

/-- The wrapper's empty-name Get produces the raw object. Its null
prototype makes GetV("toJSON") return undefined. The next Get returns
the *original* spelling, bypassing both unboxing and QuoteJSONString. -/
theorem serialize (r : Realm) (h : Heap) (o wrapper : ObjectId) (s : JSString)
    (present : h.objects o = some (frozen s)) (fresh : h.objects wrapper = none) :
    ∃ next, Runs (objectDispatch r) h (stringify r (.object o) .undefined .undefined)
      next (.ok (.string s)) := by
  have distinct : o ≠ wrapper := by intro same; subst o; rw [fresh] at present; contradiction
  let base := Ordinary.create (some r.objectProto)
  let empty : Cell := {base}
  let wrapped : Cell := {base := base.put (.str JSString.empty) ⟨.data (.object o) true,true,true⟩}
  let before := h.set wrapper empty
  let next := before.set wrapper wrapped
  have initial : before.objects wrapper = some empty := Heap.get_set _ _ _
  have full : next.objects wrapper = some wrapped := Heap.get_set _ _ _
  have raw : next.objects o = some (frozen s) := by
    unfold next before
    rw [Heap.get_other _ _ _ _ distinct,Heap.get_other _ _ _ _ distinct,present]
  refine ⟨next,.step (.alloc fresh) ?_⟩
  refine .step (.invoke initial (body := saveChange wrapper empty (true,wrapped.base)) rfl
    (.step (.write initial) .done)) ?_
  refine .loop (.more (next := (.deliver (some s),[])) (h' := next) ?_
    (.stop (result := some s) .done)) .done
  refine .step (response := .ok (.object o)) (h' := next)
    (.invoke full (body := ordinaryGet wrapper (.str JSString.empty) (.object wrapper)) rfl ?_) ?_
  · exact .step (.invoke full (body := .done (wrapped.base.own (.str JSString.empty))) rfl .done) .done
  refine .step (response := .ok .undefined) (h' := next)
    (.invoke raw (body := ordinaryGet o (key "toJSON") (.object o)) rfl ?_) ?_
  · exact .step (.invoke raw (body := .done none) rfl .done)
      (.step (.invoke raw (body := .done none) rfl .done) .done)
  refine .step (.read raw) ?_
  refine .step (response := .ok (.string s)) (h' := next)
    (.invoke raw (body := ordinaryGet o (key "rawJSON") (.object o)) rfl ?_) .done
  exact .step (.invoke raw (body := .done ((frozen s).base.own (key "rawJSON"))) rfl .done) .done

end Ecma262.Runtime.JSON.Raw

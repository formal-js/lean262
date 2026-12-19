import Ecma262.Runtime.JSONRecords

namespace Checks.JSONRecords
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Records
open Ecma262.Runtime.JSON.LiteralEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

/-- The differently escaped keys denote the same property, and the
differently escaped strings produce exactly the same ECMAScript value. -/
def text := lit "{\"a\":\"A\",\"0\":true,\"\\u0061\":\"\\u0041\"}"
def decoded := Value.string (lit "A")
def first := Tree.atom (lit "\"A\"") decoded
def last := Tree.atom (lit "\"\\u0041\"") decoded
def truth := Tree.atom (lit "true") (.boolean true)
def fields := [(lit "a",first),(lit "0",truth),(lit "a",last)]
def values := [(lit "a",decoded),(lit "0",Value.boolean true),(lit "a",decoded)]

def recordA : ParseRecord := ⟨last,lit "a",decoded,[],[]⟩
def recordZero : ParseRecord := ⟨truth,lit "0",.boolean true,[],[]⟩
def result (o : ObjectId) : ParseRecord :=
  ⟨.object fields,JSString.empty,.object o,[],[recordZero,recordA]⟩

theorem parse (choice : NumericText.Choice) : Parser.document choice text = some (.object fields) := rfl

theorem recorded (r : Realm) (h : Heap) (o : ObjectId)
    (live : h.objects o = some {base := materialize (Ordinary.create (some r.objectProto)) values}) :
    Runs (objectDispatch r) h (createJSONParseRecord r (.object fields) JSString.empty (.object o))
      h (.ok (result o)) := by
  let base := materialize (Ordinary.create (some r.objectProto)) values
  have zero : Ordinary.arrayIndex (key "0") = some 0 := by
    change (if 0 < 4294967295 ∧ ([48] : Units) = digits decimal 0 then some 0 else none) = _
    have eq : digits decimal 0 = [48] := by rw [digits.eq_1]; rfl
    simp [eq]
  have a : Ordinary.arrayIndex (key "a") = none := by
    change (if 49 < 4294967295 ∧ ([97] : Units) = digits decimal 49 then some 49 else none) = _
    have eq : digits decimal 49 = [52,57] := by
      rw [digits.eq_1]
      change digits decimal 4 ++ [57] = _
      rw [digits.eq_1]
      rfl
    simp [eq]
  have order : base.ownPropertyKeys = [key "0",key "a"] := by
    have initial : base.order = [key "a",key "0"] := rfl
    change Ordinary.arrayIndex (.str (lit "0")) = some 0 at zero
    change Ordinary.arrayIndex (.str (lit "a")) = none at a
    simp [Ordinary.ownPropertyKeys,initial,key,zero,a]
  apply object_iff.mpr
  refine ⟨h,h,[lit "0",lit "a"],[recordZero,recordA],?_,?_,?_,rfl⟩
  · exact .step (.invoke live (body := .done false) rfl .done) .done
  · apply (names_iff _).mpr
    refine .step (.invoke live (body := .done [key "0",key "a"]) (by rw [← order]; rfl) .done) ?_
    refine .step (.invoke live (body := .done (base.own (key "0"))) rfl .done) ?_
    exact .step (.invoke live (body := .done (base.own (key "a"))) rfl .done) .done
  · refine .cons (t := truth) (v := .boolean true) (h₁ := h) (h₂ := h) rfl ?_ .done ?_
    · exact ordinary_data_get r o _ _ live rfl (w := true) (e := true) (f := true) rfl _
    refine .cons (t := last) (v := decoded) (h₁ := h) (h₂ := h) rfl ?_ .done .nil
    exact ordinary_data_get r o _ _ live rfl (w := true) (e := true) (f := true) rfl _

/-- Start from the actual document, allocate its object, evaluate every
pair, traverse the object dispatch and identify the selected slice. -/
theorem end_to_end (r : Realm) (h : Heap) (o : ObjectId) (fresh : h.objects o = none) :
    ∃ final,
      Runs (objectDispatch r) h (parseJSON r text) final (.ok ⟨.object fields,.object o⟩) ∧
      Runs (objectDispatch r) final (createJSONParseRecord r (.object fields) JSString.empty (.object o))
        final (.ok (result o)) ∧
      Origin (.object fields) [.property (lit "a")] last ∧
      Records.Source r.options.roundUp text.val (lit "\"\\u0041\"") decoded := by
  let base := Ordinary.create (some r.objectProto)
  obtain ⟨final,steps⟩ := value_steps r o base values (Heap.get_set h o {base})
  obtain ⟨eval,live⟩ := field_runs r o steps (Heap.get_set _ _ _) (ready_create _)
  have saved := recorded r final o live
  have lookup : Lookup (result o) [.property (lit "a")] recordA := .property rfl .here
  have origin : Origin (.object fields) [.property (lit "a")] last :=
    (trace lookup (built_of saved)).1
  refine ⟨final,?_,saved,origin,source_of_origin (parse _) origin⟩
  have allocated : Runs (objectDispatch r) h (evalObject r (programs values)) final (.ok (.object o)) :=
    .step (.alloc fresh) eval
  exact Runs.bind_normal (k := fun v => .done (ParseResult.mk (.object fields) v)) allocated .done

/-- The reviver for "a" receives the second spelling, including the
quotes and backslash. Decoding and re-encoding the value would differ. -/
theorem escaped_source (r : Realm) (h : Heap) (o ctx : ObjectId)
    (live : h.objects o = some {base := materialize (Ordinary.create (some r.objectProto)) values})
    (fresh : h.objects ctx = none) :
    let base := Ordinary.create (some r.objectProto)
    let textProperty := data (.string (lit "\"\\u0041\""))
    let filled := base.put (key "source") textProperty
    Runs (objectDispatch r) h (Revive.visit r o (lit "a") (some recordA))
      ((h.set ctx {base}).set ctx {base := filled})
      (.ok (.walk ⟨o,lit "a",decoded,ctx⟩ .leaf)) := by
  intro base textProperty filled
  have saved := recorded r h o live
  have lookup : Lookup (result o) [.property (lit "a")] recordA := .property rfl .here
  have origin : Origin (.object fields) [.property (lit "a")] last :=
    (trace lookup (built_of saved)).1
  have getVal : Runs (objectDispatch r) h (get o (key "a")) h (.ok decoded) :=
    ordinary_data_get r o _ _ live rfl (w := true) (e := true) (f := true) rfl _
  have created : Runs (objectDispatch r) h (ordinaryObjectCreate (some r.objectProto))
      (h.set ctx {base}) (.ok ctx) := .step (.alloc fresh) .done
  obtain ⟨s,v,matched,_,run⟩ := visit_source (keyName := lit "a") (parse r.options.roundUp)
    saved lookup (by decide) getVal created
  have eq := matched.unique origin
  cases eq
  apply run
  have allocated : (h.set ctx {base}).objects ctx = some {base} := Heap.get_set _ _ _
  exact .step (.invoke allocated (body := saveChange ctx {base} (true,filled)) rfl
    (.step (.write allocated) .done)) .done

def arr (r : Realm) : Cell :=
  {base := (arrayBase (some r.arrayProto) 1).put (key "0") (data decoded),flavor := .array}

theorem array_snapshot (r : Realm) (h : Heap) (o : ObjectId) (live : h.objects o = some (arr r)) :
    Runs (objectDispatch r) h (createJSONParseRecord r (.array [last]) JSString.empty (.object o))
      h (.ok ⟨.array [last],JSString.empty,.object o,[⟨last,lit "0",decoded,[],[]⟩],[]⟩) := by
  apply array_iff.mpr
  let len := Number.ofInt ((Extended.finite (Number.ofInt 1).intForBits).clamp (2^53-1))
  refine ⟨h,h,len.intForBits.toNat,_,?_,?_,?_,rfl⟩
  · exact .step (.invoke live (body := .done true) rfl .done) .done
  · refine .step (h' := h) (response := .ok (.number (Number.ofInt 1))) (.invoke live (body := ordinaryGet o lengthKey (.object o)) rfl ?_) ?_
    · exact .step (.invoke live (body := .done ((arr r).base.own lengthKey)) rfl .done) .done
    · exact .done
  · refine .cons (k := lit "0") (v := decoded) (h₁ := h) (h₂ := h) (h₃ := h) ?_ ?_ .done .nil
    · exact .step (.format (n := Number.ofInt 0) (b := decimal) (s := lit "0") rfl) .done
    · refine .step (.invoke live (body := ordinaryGet o (key "0") (.object o)) rfl ?_) .done
      exact .step (.invoke live (body := .done ((arr r).base.own (key "0"))) rfl .done) .done

end Checks.JSONRecords

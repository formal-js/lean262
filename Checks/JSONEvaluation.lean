import Ecma262.Runtime.JSONEvaluation

namespace Checks.JSONEvaluation
open Ecma262 Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.LiteralEvaluation
open Ecma262.Runtime.LiteralObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem nested (r : Realm) :
    parseJSON r (lit "{\"__proto__\":[{}],\"\\u005f_proto__\":null}") =
      (do
        let t : Tree := .object [(lit "__proto__",.array [.object []]),
          (lit "__proto__",.atom (lit "null") .null)]
        return ⟨t,← literalTree r t⟩) :=
  parsed r _ _ rfl

theorem duplicate_context (r : Realm) (p q : IR.Code) (plain : Plain p ∧ Plain q) :
    let fields := [(lit "__proto__",p),(lit "__proto__",q)]
    let parts : List Syntax.Part := [.word [123],.literal (.definitions (fields.map memberCode)),.word [125]]
    objectParts parts false = .error .syntaxError ∧
      objectParts parts true = .ok (Syntax.result (.object (fields.map memberCode) true)) ∧
      (IR.Code.object (fields.map memberCode) true).denote r =
        operand (evalObject r (fields.map fun f => (f.1,valueOf r f.2))) := by
  refine ⟨rfl,object_translation _,object_denote r _ ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro f (rfl|rfl)
  · exact plain.1
  · exact plain.2

theorem overwrite (r : Realm) (o : ObjectId) (k : JSString) (first middle last : Value)
    (fresh : h.objects o = none) :
    let fields := [(lit "__proto__",first),(k,middle),(lit "__proto__",last)]
    ∃ h' a, Runs (objectDispatch r) h (evalObject r (programs fields)) h' (.ok (.object o)) ∧
      h'.objects o = some {base := a} ∧ a.prototype = some r.objectProto ∧
      a.own (key "__proto__") = some (data last) := by
  intro fields
  obtain ⟨h',a,run,found,proto,own⟩ := value_object r o fields fresh
  exact ⟨h',a,run,found,proto,own (lit "__proto__")⟩

theorem overwritten_rhs_still_evaluates (r : Realm) (o : ObjectId) (k : JSString)
    (p q : Program Value) (δ : Dispatch)
    (fresh : h.objects o = none)
    (early : Runs δ (h.set o {base := Ordinary.create (some r.objectProto)}) p h' (.error e)) :
    Runs δ h (objectLiteral r ([(k,p),(k,q)].map member) true) h' (.error e) := by
  rw [← object_eq]
  change Runs δ h (Program.bind (ordinaryObjectCreate (some r.objectProto))
    (fun obj => objectTail obj [(k,p),(k,q)])) h' (.error e)
  apply Runs.bind_normal (a := o) (.step (.alloc fresh) .done)
  rw [object_cons]
  exact Runs.bind_abrupt early

theorem array_tail_at_boundary (r : Realm) (o : ObjectId) (p : Program Value)
    (items : List (Program Value)) :
    Program.bind (arrayAccumulation r o 4294967295 ((p::items).map element))
        (fun _ => .done (.object o : Value)) =
      Program.bind p (fun v => Program.bind (indexKey 4294967295) fun k =>
        Program.bind (createDataPropertyOrThrow o k v) fun _ => arrayTail o (2^32) items) := by
  rw [← array_tail,array_cons]

theorem boundary_length_unchanged (a : Ordinary) (v : Value) :
    (a.defineOwnProperty (key "4294967295") (dataDescriptor v)).2.own lengthKey =
      a.own lengthKey :=
  Ordinary.define_local _ _ _ _ (by decide)

theorem valid_text_exceeds_array_length (choice : NumericText.Choice) :
    ∃ s items, Parser.document choice s = some (.array items) ∧
      Grammar.JSONText.Text (UTF16.stringToCodePoints s) ∧
      ∀ (c : Cell) (w : Bool), ¬arrayLength c items.length w := by
  obtain ⟨s,items,_,accept,bound⟩ := ArrayBoundary.length_obstruction
  exact ⟨s,items,accept choice,(Grammar.JSONText.exact choice _).mp ⟨_,accept choice⟩,
    fun c w len => bound c _ w len rfl⟩

end Checks.JSONEvaluation

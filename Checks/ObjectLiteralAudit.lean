import Ecma262.Runtime.ObjectLiteralAudit

namespace Checks.ObjectLiteralAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Ecma262.Runtime.ObjectLiteralAudit
open Ecma262.Runtime.LiteralObjects
open Ecma262.Runtime.JSON.LiteralEvaluation (data ready_create read_operand)
open LoopAudit (compile pieces slot)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {h final : Heap} {r : Realm} {obj : ObjectId} {opts : ScriptSyntax.Options}

def braces : Grammar.Stream := [⟨[123],false,[]⟩,⟨[125],false,[]⟩]

def empty (c : Config) : Parse c .ObjectLiteral [] braces :=
  .call (part := braces) (ts := []) (r := ⟨[],[.word [123],.word [125]],.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done

theorem empty_object (r : Realm) (c : Config) (path : List Nat) (tail : Bool)
    (fresh : h.objects obj = none) :
    ∃ x : Runtime.Syntax.Expr, compile r opts (root (empty c)) path c tail = .ok (.expr x) ∧
      Runs (ecmaDispatch r opts) h (evalValue r (x.eval r))
        (h.set obj (initial r)) (.ok (.object obj)) := by
  have kids : pieces r opts .ObjectLiteral (root (empty c)).children path c tail =
      .ok [.word [123],.word [125]] := rfl
  have types : Inputs ((root (empty c)).children.map slot)
      [.word [123],.word [125]] := .cons .terminal (.cons .terminal .nil)
  obtain ⟨_,built,compiled⟩ := parsed (by decide) (empty c) kids types
  cases built
  refine ⟨{code := .object [] false},compiled,?_⟩
  change Runs _ h (evalValue r (JSON.LiteralEvaluation.operand (objectLiteral r [] false))) _ _
  rw [read_operand]
  exact .step (.alloc fresh) .done

def proto := lit "__proto__"

/-- A static setter establishes the null prototype. A subsequent computed
spelling of the same key defines an own data property. -/
def mixed (r : Realm) (v : Value) : List LiteralDefinition :=
  [.pair (textName proto) (.done (.value .null)) none,
   .pair (computedName r (.done (.value (.string proto)))) (.done (.value v)) none]

/-- The lowered definitions, which denote `mixed`. -/
def mixedCode (v : Value) : List IR.Property :=
  [.pair (.text proto) (.literal .null),.pair (.computed (.literal (.string proto))) (.literal v)]

theorem mixed_denote (r : Realm) (v : Value) : (mixedCode v).map (·.denote r) = mixed r v := rfl

theorem mixed_result (r : Realm) (v : Value) (fresh : h.objects obj = none) :
    duplicateProto (mixedCode v) false = false ∧
    ∃ final a, Runs (ecmaDispatch r) h (objectLiteral r (mixed r v)) final (.ok (.object obj)) ∧
      final.objects obj = some {base := a} ∧ a.prototype = none ∧
      a.own (.str proto) = some (data v) := by
  let first := h.set obj (initial r)
  let second := first.set obj {base := Ordinary.create none}
  let result := (Ordinary.create none).put (.str proto) (data v)
  have live : first.objects obj = some (initial r) := Heap.get_set ..
  have change : Executes (ecmaDispatch r) first (.invoke obj (.setProto none)) second (.ok true) := by
    refine .invoke live (body := ordinarySetPrototypeOf obj (initial r) none) rfl ?_
    exact .step (.write live) .done
  have define := (Fresh.data_exact (r := r) (opts := {}) (host := {}) (policy := none)
    (show second.objects obj = some {base := Ordinary.create none} from Heap.get_set ..)
    (ready_create none) (.str proto) v).run
  refine ⟨rfl,second.set obj {base := result},result,?_,Heap.get_set ..,rfl,?_⟩
  · apply (object_iff _).mpr
    refine ⟨obj,fresh,.inl ⟨?_,rfl⟩⟩
    refine .inl ⟨second,(),?_,.inl ⟨_,(),?_,rfl,rfl⟩⟩
    · rw [one,← run_pair]
      exact Runs.step change .done
    · rw [one,← run_pair]
      exact define
  · simp [result,Ordinary.put]


theorem json_duplicate (r : Realm) (v : Value) (fresh : h.objects obj = none) :
    let fields := [(proto,Value.null),(proto,v)]
    ∃ final a, Runs (ecmaDispatch r) h (JSON.evalObject r (JSON.LiteralEvaluation.programs fields))
      final (.ok (.object obj)) ∧ final.objects obj = some {base := a} ∧
      a.prototype = some r.objectProto ∧ a.own (.str proto) = some (data v) := by
  intro fields
  obtain ⟨a,live,prototype,own⟩ := Fresh.written_properties r h obj fields
  exact ⟨_,a,(Fresh.ecma_json fields).mpr ⟨obj,fresh,rfl,rfl⟩,live,prototype,own proto⟩

theorem accessor_order (r : Realm) (getter setter : ObjectId) (k : Key)
    (live : h.objects obj = some {base := Ordinary.create (some r.objectProto)}) :
    ∃ mid final a,
      Runs (ecmaDispatch r) h (definePropertyOrThrow obj k (accessorMethodDescriptor setter true true))
        mid (.ok ()) ∧
      Runs (ecmaDispatch r) mid (definePropertyOrThrow obj k (accessorMethodDescriptor getter false true))
        final (.ok ()) ∧
      final.objects obj = some {base := a} ∧
      a.own k = some ⟨.accessor (some getter) (some setter),true,true⟩ := by
  have initial := ready_create (some r.objectProto)
  have ok := Fresh.method_preserves (k := k) initial (.standard .setter) setter
  have first := (Fresh.definition r {} {} none live initial k
    ((Kind.standard .setter).descriptor setter)).run
  have second := (Fresh.definition r {} {} none (Heap.get_set h obj _) ok k
    ((Kind.standard .getter).descriptor getter)).run
  exact ⟨_,_,_,first,second,Heap.get_set ..,Fresh.getter_after_setter ..⟩


def sourceCell (s : SymbolId) (v : Value) : Cell :=
  {base := (Ordinary.create none).put (.sym s) ⟨.data v false,true,false⟩}

/-- A spread reads an enumerable symbol, copying the value to a *fresh*
writable, configurable data property. A later throwing key leaves this
write intact and prevents evaluation of its own RHS and the suffix. -/
theorem spread_before_throw (r : Realm) (s : SymbolId) (v : Value) (err : Abrupt)
    (rhs : Evaluation) (later : List LiteralDefinition)
    (fresh : h.objects obj = none) (source : h.objects src = some (sourceCell s v)) :
    let defs := LiteralDefinition.spread (.done (.value (.object src))) ::
      .pair (computedName r (.fail err)) rhs none :: later
    let created := h.set obj (initial r)
    let written := created.set obj {base :=
      (Ordinary.create (some r.objectProto)).put (.sym s) (data v)}
    Runs (ecmaDispatch r) h (objectLiteral r defs) written (.error err) := by
  intro defs created written
  have ne : src ≠ obj := by
    intro eq
    subst src
    rw [fresh] at source
    contradiction
  have srcLive : created.objects src = some (sourceCell s v) :=
    (Heap.get_other h obj src _ ne).trans source
  have createdLive : created.objects obj = some {base := Ordinary.create (some r.objectProto)} :=
    Heap.get_set ..
  have srcOwn : (sourceCell s v).base.own (.sym s) = some ⟨.data v false,true,false⟩ := by
    simp [sourceCell,Ordinary.put]
  have own : Runs (ecmaDispatch r) created (invoke src (.own (.sym s))) created
      (.ok (some ⟨.data v false,true,false⟩)) := by
    refine .step (.invoke srcLive (body := .done (some ⟨.data v false,true,false⟩)) ?_ .done) .done
    change some (Program.done ((sourceCell s v).base.own (.sym s))) = _
    rw [srcOwn]
  have read : Runs (ecmaDispatch r) created (get src (.sym s)) created (.ok v) := by
    refine .step (.invoke srcLive (body := ordinaryGet src (.sym s) (.object src)) rfl ?_) .done
    cases own with
    | step step done => cases done; exact .step step .done
  have write : Runs (ecmaDispatch r) created (createDataPropertyOrThrow obj (.sym s) v)
      written (.ok ()) := (Fresh.data_exact createdLive (ready_create _) _ _).run
  apply (object_iff _).mpr
  refine ⟨obj,fresh,.inr ⟨err,.inl ⟨written,(),?_,.inr ⟨err,?_,rfl⟩⟩,rfl⟩⟩
  · have keys : ReferenceRecords.method (ecmaDispatch r) src .ownKeys created created
        (.ok [.sym s]) := by
      have order : (sourceCell s v).base.ownPropertyKeys = [.sym s] := by
        simp [sourceCell,Ordinary.ownPropertyKeys,Ordinary.create,Ordinary.put,Ordinary.arrayIndex]
      refine ⟨_,_,srcLive,rfl,?_⟩
      change Runs _ _ (.done (sourceCell s v).base.ownPropertyKeys) _ _
      rw [order]
      exact .done
    rw [one]
    refine .inl ⟨created,.object src,?_,?_⟩
    · rw [← ReferenceRecords.run_eval]
      exact Runs.done
    · change DestructuringAudit.copy _ _ _ _ _ _ _ _
      rw [DestructuringAudit.copy,ite_eq_right (by simp),ReferenceRecords.objectFor,
        ReferenceRecords.followed_success]
      refine .inl ⟨_,_,keys,.inl ⟨written,(),?_,rfl,rfl⟩⟩
      rw [DestructuringAudit.copyOne,ite_eq_right (by simp)]
      refine .inl ⟨created,some ⟨.data v false,true,false⟩,?_,?_⟩
      · rw [← ReferenceRecords.run_invoke]
        exact own
      · refine .inl ⟨created,v,?_,?_⟩
        · rw [← ReferenceRecords.run_invoke]
          exact read
        · rw [← DestructuringAudit.run_define]
          exact write
  · rw [one,← run_pair]
    exact Runs.done


/-- ParseJSON sees duplicate keys after decoding the escape. With real
dispatch the later definition wins and the prototype is unaffected.
For ordinary object syntax the same two colon keys are rejected. -/
def text := lit "{\"__proto__\":null,\"__pr\\u006fto__\":true}"

def tree : JSON.Tree := .object [
  (proto,.atom (lit "null") .null),
  (proto,.atom (lit "true") (.boolean true))]

theorem decoded_document (choice : NumericText.Choice) :
    JSON.Parser.document choice text = some tree := rfl

theorem decoded_duplicate (r : Realm) (fresh : h.objects obj = none) :
    let fields := [(proto,Value.null),(proto,Value.boolean true)]
    ObjectLiteralAudit.result ([(proto,IR.Code.literal .null),(proto,.literal (.boolean true))].map
      JSON.LiteralEvaluation.memberCode) = .error .syntaxError ∧
    ∃ final a, Runs (ecmaDispatch r) h (JSON.parseJSON r text) final (.ok ⟨tree,.object obj⟩) ∧
      final.objects obj = some {base := a} ∧ a.prototype = some r.objectProto ∧
      a.own (.str proto) = some (data (.boolean true)) := by
  intro fields
  obtain ⟨last,a,ran,state⟩ := json_duplicate r (.boolean true) fresh
  refine ⟨rfl,last,a,?_,state⟩
  unfold JSON.parseJSON
  rw [decoded_document]
  exact Runs.bind_normal (k := fun v => .done (JSON.ParseResult.mk tree v)) ran .done

end Checks.ObjectLiteralAudit

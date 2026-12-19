module

public import Ecma262.Runtime.FundamentalConstructors.Realm
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Prototypes (r : Realm) (h : Heap) : Prop where
  object : ∃ c, h.objects r.objectProto = some c ∧ c.flavor = .immutablePrototype ∧
    c.base.prototype = none ∧ c.base.extensible = true ∧ c.typedArray = none ∧
    c.callable = false ∧ c.constructor = false
  function : ∃ c, h.objects r.functionProto = some c ∧ c.realm = some r ∧
    c.flavor = .builtin .functionProto ∧ c.callable = true ∧ c.constructor = false ∧
    c.base.prototype = some r.objectProto ∧ c.base.own (key "prototype") = none ∧
    c.base.own lengthKey = some (metadata (.number Number.zero)) ∧
    c.base.own (key "name") = some (metadata (.string JSString.empty))
  boolean : ∃ c, h.objects r.booleanProto = some c ∧ c.flavor = .ordinary ∧
    c.base.prototype = some r.objectProto ∧ c.typedArray = none ∧
    c.primitive = some (.boolean false)
  symbol : ∃ c, h.objects r.symbolProto = some c ∧ c.flavor = .ordinary ∧
    c.base.prototype = some r.objectProto ∧ c.typedArray = none ∧
    c.primitive = none ∧ c.undefinedSlots = []

def verifyPrototypes (r : Realm) (h : Heap) : Bool :=
  (h.objects r.objectProto).any (fun c =>
    match c.flavor with
    | .immutablePrototype => c.base.prototype.isNone && c.base.extensible &&
        c.typedArray.isNone && !c.callable && !c.constructor
    | _ => false) &&
  (h.objects r.functionProto).any (fun c =>
    match c.flavor with
    | .builtin .functionProto => decide (c.callable = true ∧ c.constructor = false ∧
        c.base.prototype = some r.objectProto ∧ c.base.own (key "prototype") = none ∧
        c.base.own lengthKey = some (metadata (.number Number.zero)) ∧
        c.base.own (key "name") = some (metadata (.string JSString.empty)))
    | _ => false) &&
  (h.objects r.booleanProto).any (fun c =>
    match c.flavor,c.primitive with
    | .ordinary,some (.boolean false) =>
      decide (c.base.prototype = some r.objectProto) && c.typedArray.isNone
    | _,_ => false) &&
  (h.objects r.symbolProto).any (fun c =>
    match c.flavor with
    | .ordinary => decide (c.base.prototype = some r.objectProto) &&
      c.typedArray.isNone && c.primitive.isNone && c.undefinedSlots.isEmpty
    | _ => false)

theorem prototypes_sound {r : Realm} {h : Heap} (owners : RealmAudit.Index.AllOwned r h)
    (ok : verifyPrototypes r h = true) : Prototypes r h := by
  simp only [verifyPrototypes,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨obj,fn⟩,b⟩,s⟩ := ok
  constructor
  · cases found : h.objects r.objectProto with
    | none => simp [found] at obj
    | some c =>
      simp only [found,Option.any_some] at obj
      split at obj <;> try contradiction
      simp at obj
      exact ⟨c,rfl,by assumption,obj.1.1.1.1,obj.1.1.1.2,obj.1.1.2,obj.1.2,obj.2⟩
  · cases found : h.objects r.functionProto with
    | none => simp [found] at fn
    | some c =>
      simp only [found,Option.any_some] at fn
      split at fn <;> try contradiction
      have props := of_decide_eq_true fn
      exact ⟨c,rfl,owners _ _ found props.1,by assumption,props⟩
  · cases found : h.objects r.booleanProto with
    | none => simp [found] at b
    | some c =>
      simp only [found,Option.any_some] at b
      split at b <;> try contradiction
      simp at b
      exact ⟨c,rfl,by assumption,b.1,b.2,by assumption⟩
  · cases found : h.objects r.symbolProto with
    | none => simp [found] at s
    | some c =>
      simp only [found,Option.any_some] at s
      split at s <;> try contradiction
      simp at s
      exact ⟨c,rfl,by assumption,s.1.1.1,s.1.1.2,s.1.2,s.2⟩

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap}

/-- The single override of the ordinary internal methods is
[[SetPrototypeOf]]. Every other method uses the ordinary algorithm
on the current cell, independently of the dispatcher's caller realm. -/
theorem Prototypes.object_methods (verified : Prototypes r h) :
    ∃ c, h.objects r.objectProto = some c ∧ c.base.prototype = none ∧
      c.base.extensible = true ∧ ∀ {α} (m : Method α),
        (ecmaDispatch initial opts host policy).body h.contexts r.objectProto c m =
          match m with
          | .setProto p => some (.done (decide (p = none)))
          | other => ordinaryBody r.objectProto c other := by
  obtain ⟨c,found,flavor,root,ext,noTyped,_⟩ := verified.object
  refine ⟨c,found,root,ext,?_⟩
  intro α m
  simp only [ecmaDispatch,runtimeDispatch,flavor,noTyped,Option.isSome_none,ite_false,
    Bool.false_eq_true,objectDispatch]
  cases m <;> first | rfl | simp [immutableBody,root]

theorem Prototypes.set_prototype (verified : Prototypes r h) (p : Option ObjectId) :
    Runs (ecmaDispatch initial opts host policy) h (invoke r.objectProto (.setProto p)) h
      (.ok (decide (p = none))) := by
  obtain ⟨_,found,_,_,methods⟩ :=
    verified.object_methods (initial := initial) (opts := opts) (host := host) (policy := policy)
  exact .step (.invoke found (methods (.setProto p)) .done) .done

theorem Prototypes.unbox (verified : Prototypes r h) (δ : Dispatch) :
    Runs δ h (thisBooleanValue (.object r.booleanProto)) h (.ok false) ∧
    Runs δ h (thisSymbolValue (.object r.symbolProto)) h (.error (.fault .typeError)) := by
  obtain ⟨_,b,_,_,_,slot⟩ := verified.boolean
  obtain ⟨_,s,_,_,_,empty,_⟩ := verified.symbol
  constructor
  · refine .step (.read b) ?_
    simp only [Program.bind,slot]
    exact .done
  · refine .step (.read s) ?_
    simp only [Program.bind,empty]
    exact .done

theorem Prototypes.function_call (verified : Prototypes r h) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object r.functionProto) recv args)
      h (.ok .undefined) ∧
    ∃ c, h.objects r.functionProto = some c ∧ ∀ target,
      (ecmaDispatch initial opts host policy).body h.contexts r.functionProto c
        (.construct args target) = none := by
  obtain ⟨c,found,owner,flavor,callable,disabled,_⟩ := verified.function
  constructor
  · refine .step (.read found) ?_
    simp only [Program.bind,callable,ite_true]
    refine .step (.invoke found (body := withContext {realm := r,function := some r.functionProto}
      (exposeThrow r (Program.done Value.undefined))) ?_ ?_) .done
    · simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some]
      rfl
    · exact .step .contexts (.step .replaceContexts (.step .replaceContexts .done))
  · refine ⟨c,found,fun target => ?_⟩
    simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,disabled]

end Ecma262.Runtime.FundamentalConstructors

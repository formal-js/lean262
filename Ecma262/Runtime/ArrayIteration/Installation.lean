module

public import Ecma262.Runtime.ArrayPublic

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardObjects

def Next (r : Realm) (h : Heap) (f : ObjectId) :=
  own h r.arrayIteratorProto (key "next") = some (Attributes.data {} (.object f)) ∧
  Entry r h f .arrayNext (lit "next") 0 false

structure Installed (r : Realm) (h : Heap) : Prop where
  prototype : ∃ c, h.objects r.arrayIteratorProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.iteratorProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false ∧ c.arrayIterator = none ∧
    c.base.own (key "constructor") = none ∧ c.base.order = [key "next",.sym r.tagSymbol]
  tag : own h r.arrayIteratorProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "Array Iterator")))
  next : ∃ f, Next r h f

def verify (r : Realm) (h : Heap) :=
  ((h.objects r.arrayIteratorProto).any fun c =>
    match c.flavor with
    | .ordinary =>
      decide (c.typedArray.isNone = true ∧ c.base.prototype = some r.iteratorProto ∧
        c.base.extensible = true ∧ c.callable = false ∧ c.constructor = false ∧
        c.arrayIterator.isNone = true ∧ c.base.own (key "constructor") = none ∧
        c.base.order = [key "next",.sym r.tagSymbol])
    | _ => false) &&
  decide (own h r.arrayIteratorProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "Array Iterator")))) &&
  match own h r.arrayIteratorProto (key "next") with
  | some ⟨.data (.object f) true,false,true⟩ =>
    (h.objects f).any fun c =>
      match c.flavor with
      | .builtin .arrayNext =>
        decide (c.callable = true ∧ c.constructor = false ∧
          c.base.prototype = some r.functionProto ∧ c.base.own (key "name") =
            some (metadata (.string (lit "next"))) ∧
          c.base.own lengthKey = some (metadata (.number (.ofInt 0))))
      | _ => false
  | _ => false

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨c,found,checked⟩,tag⟩,method⟩ := ok
  refine ⟨?_,tag,?_⟩
  · split at checked <;> try contradiction
    simp only [decide_eq_true_eq,Option.isNone_iff_eq_none] at checked
    exact ⟨c,found,by assumption,checked⟩
  split at method <;> try contradiction
  rename_i f link
  simp only [Option.any_eq_true] at method
  obtain ⟨b,atF,test⟩ := method
  split at test <;> try contradiction
  rw [decide_eq_true_eq] at test
  exact ⟨f,link,b,atF,owners _ _ atF test.1,by assumption,test⟩

end Ecma262.Runtime.ArrayIteration

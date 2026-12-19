module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Initial intrinsics, read from the heap after installation. The prototype
has ordinary object behavior. In particular, no FunctionSlots can be
recovered from its flavor. -/
structure Record (r : Realm) (h : Heap) : Prop where
  function : ∃ c, h.objects r.asyncFunctionConstructor = some c ∧ c.realm = some r ∧
    c.flavor = .builtin .asyncFunctionCtor ∧ c.callable = true ∧ c.constructor = true ∧
    c.base.prototype = some r.functionConstructor ∧ c.base.extensible = true ∧
    c.base.own (key "name") = some (metadata (.string (lit "AsyncFunction"))) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt 1)))
  ordinary : ∃ c, h.objects r.asyncFunctionProto = some c ∧ c.flavor = .ordinary ∧
    c.callable = false ∧ c.constructor = false ∧ c.realm = none ∧ c.homeObject = none ∧
    c.typedArray = none ∧ c.undefinedSlots = [] ∧ c.fields = [] ∧ c.privateMethods = [] ∧
    c.base.prototype = some r.functionProto ∧ c.base.extensible = true
  forward : own h r.asyncFunctionConstructor (key "prototype") =
    some (constant.data (.object r.asyncFunctionProto))
  backward : own h r.asyncFunctionProto (key "constructor") =
    some (readOnly.data (.object r.asyncFunctionConstructor))
  tag : own h r.asyncFunctionProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "AsyncFunction")))
  hidden : own h r.globalObject (key "AsyncFunction") = none

private def ctor : Flavor → Bool
  | .builtin .asyncFunctionCtor => true
  | _ => false

private def plain (c : Cell) : Bool :=
  match c.flavor with
  | .ordinary =>
    !c.callable && !c.constructor && c.realm.isNone && c.homeObject.isNone &&
    c.typedArray.isNone && c.undefinedSlots.isEmpty && c.fields.isEmpty && c.privateMethods.isEmpty
  | _ => false

def verify (r : Realm) (h : Heap) : Bool :=
  ((h.objects r.asyncFunctionConstructor).any fun c => ctor c.flavor &&
    decide (c.callable = true ∧ c.constructor = true ∧
      c.base.prototype = some r.functionConstructor ∧ c.base.extensible = true ∧
      c.base.own (key "name") = some (metadata (.string (lit "AsyncFunction"))) ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt 1))))) &&
  ((h.objects r.asyncFunctionProto).any fun c => plain c &&
    decide (c.base.prototype = some r.functionProto ∧ c.base.extensible = true)) &&
  decide (own h r.asyncFunctionConstructor (key "prototype") =
       some (constant.data (.object r.asyncFunctionProto)) ∧
    own h r.asyncFunctionProto (key "constructor") =
       some (readOnly.data (.object r.asyncFunctionConstructor)) ∧
    own h r.asyncFunctionProto (.sym r.tagSymbol) =
       some (readOnly.data (.string (lit "AsyncFunction"))) ∧
    own h r.globalObject (key "AsyncFunction") = none)

theorem sound {r : Realm} {h : Heap} (owners : RealmAudit.Index.AllOwned r h)
    (ok : verify r h = true) : Record r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨make,ordinary⟩,forward,backward,tag,hidden⟩ := ok
  refine ⟨?_,?_,forward,backward,tag,hidden⟩
  · cases found : h.objects r.asyncFunctionConstructor with
    | none => simp [found] at make
    | some c =>
      simp only [found,Option.any_some,Bool.and_eq_true_iff,decide_eq_true_eq] at make
      refine ⟨c,rfl,owners _ _ found make.2.1,?_,make.2⟩
      have mark := make.1
      unfold ctor at mark
      split at mark <;> first | assumption | contradiction
  · cases found : h.objects r.asyncFunctionProto with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some,Bool.and_eq_true_iff,decide_eq_true_eq] at ordinary
      have no := ordinary.1
      unfold plain at no
      split at no <;> try contradiction
      simp at no
      obtain ⟨⟨⟨⟨⟨⟨⟨callable,construct⟩,owner⟩,home⟩,typed⟩,slots⟩,fields⟩,privateMethods⟩ := no
      exact ⟨c,rfl,by assumption,callable,construct,owner,home,typed,slots,fields,privateMethods,ordinary.2⟩

end Ecma262.Runtime.AsyncFunctionAudit

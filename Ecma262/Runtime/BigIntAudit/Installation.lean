module

public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.StandardConstructors.Family
public import Ecma262.Runtime.RealmStages.Remaining

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200


inductive Method
  | asIntN | asUintN | toString | valueOf | toLocaleString
  deriving DecidableEq

def methods : List Method := [.asIntN,.asUintN,.toString,.valueOf,.toLocaleString]

namespace Method

def target (r : Realm) : Method → ObjectId
  | .asIntN | .asUintN => r.bigintConstructor
  | _ => r.bigintProto

def code : Method → Builtin
  | .asIntN => .bigintAsIntN
  | .asUintN => .bigintAsUintN
  | .toString => .bigintString
  | .valueOf => .bigintValue
  | .toLocaleString => .localeFormat .bigint

def name : Method → JSString
  | .asIntN => lit "asIntN"
  | .asUintN => lit "asUintN"
  | .toString => lit "toString"
  | .valueOf => lit "valueOf"
  | .toLocaleString => lit "toLocaleString"

def arity : Method → Nat
  | .asIntN | .asUintN => 2
  | _ => 0

theorem complete (op : Method) : op ∈ methods := by cases op <;> decide

end Method

def Link (r : Realm) (h : Heap) (op : Method) (fn : ObjectId) : Prop :=
  own h (op.target r) (.str op.name) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn op.code op.name op.arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  global : own h r.globalObject (key "BigInt") = some (Attributes.data {} (.object r.bigintConstructor))
  ctor : StandardConstructors.Installed r h .bigint
  tag : own h r.bigintProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "BigInt")))
  prototype : ∃ c, h.objects r.bigintProto = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.primitive = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false
  methods : ∀ op : Method, ∃ fn, Link r h op fn

private def identify : Flavor → Option Method
  | .builtin .bigintAsIntN => some .asIntN
  | .builtin .bigintAsUintN => some .asUintN
  | .builtin .bigintString => some .toString
  | .builtin .bigintValue => some .valueOf
  | .builtin (.localeFormat .bigint) => some .toLocaleString
  | _ => none

private theorem identify_exact (found : identify f = some op) : f = .builtin op.code := by
  unfold identify at found
  split at found <;> cases found <;> rfl

private def member (r : Realm) (h : Heap) (op : Method) : Bool :=
  match own h (op.target r) (.str op.name) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string op.name)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  StandardConstructors.test r h &&
  decide (own h r.globalObject (key "BigInt") = some (Attributes.data {} (.object r.bigintConstructor)) ∧
    own h r.bigintProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "BigInt")))) &&
  ((h.objects r.bigintProto).any fun c =>
    match c.flavor with
    | .ordinary => decide (c.typedArray.isNone = true ∧ c.primitive = none ∧
        c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
        c.callable = false ∧ c.constructor = false)
    | _ => false) &&
  methods.all (member r h)

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨ctor,global,tag⟩,c,found,test⟩,all⟩ := ok
  refine ⟨global,StandardConstructors.installed owners ctor .bigint,tag,?_,?_⟩
  · split at test <;> try contradiction
    simp at test
    exact ⟨c,found,by assumption,test⟩
  intro op
  have checked := List.all_eq_true.mp all op op.complete
  simp only [member] at checked
  split at checked <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨f,seen,code,callable,rest⟩ := checked
  exact ⟨_,link,f,seen,owners _ _ seen callable,identify_exact code,callable,rest⟩

open RealmStages in
theorem installer (r : Realm) :
    (bigIntPart r).program = installBigInt r ∧
    Intrinsic.BigInt.binding r = (lit "BigInt",r.bigintConstructor) :=
  ⟨bigIntPart_eq r,rfl⟩

end Ecma262.Runtime.BigIntAudit

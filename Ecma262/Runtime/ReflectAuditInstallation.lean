module

public import Ecma262.Runtime.RealmStages.Tables
public import Ecma262.Runtime.WeakConstructors.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open RealmStages

theorem intrinsic (r : Realm) :
    Intrinsic.Reflect.binding r = (lit "Reflect",r.reflectObject) ∧
    Intrinsic.Reflect.globalName = some (lit "Reflect") ∧ Intrinsic.Reflect ∈ Intrinsic.others := by
  refine ⟨rfl,rfl,?_⟩
  decide

def methods : List ReflectMethod :=
  [.apply,.construct,.defineProperty,.deleteProperty,.get,.getOwnPropertyDescriptor,
    .getPrototypeOf,.has,.isExtensible,.ownKeys,.preventExtensions,.set,.setPrototypeOf]

def label : ReflectMethod → JSString
  | .apply => lit "apply"
  | .construct => lit "construct"
  | .defineProperty => lit "defineProperty"
  | .deleteProperty => lit "deleteProperty"
  | .get => lit "get"
  | .getOwnPropertyDescriptor => lit "getOwnPropertyDescriptor"
  | .getPrototypeOf => lit "getPrototypeOf"
  | .has => lit "has"
  | .isExtensible => lit "isExtensible"
  | .ownKeys => lit "ownKeys"
  | .preventExtensions => lit "preventExtensions"
  | .set => lit "set"
  | .setPrototypeOf => lit "setPrototypeOf"

def arity : ReflectMethod → Nat
  | .apply | .defineProperty | .set => 3
  | .construct | .deleteProperty | .get | .getOwnPropertyDescriptor | .has | .setPrototypeOf => 2
  | .getPrototypeOf | .isExtensible | .ownKeys | .preventExtensions => 1

theorem complete (op : ReflectMethod) : op ∈ methods := by
  cases op <;> simp [methods]

theorem distinct : methods.length = 13 ∧ (methods.map label).Nodup := by decide +kernel

theorem installation (r : Realm) :
    execute r (table r.reflectObject (methods.map fun op => (label op,arity op,.reflect op)) ++
      [.put r.reflectObject (.sym r.tagSymbol) (.string (lit "Reflect")) false true] ++
      table r.proxyConstructor [(lit "revocable",2,.proxyRevocable)]) = installReflection r :=
  reflection_eq r

def Link (r : Realm) (h : Heap) (op : ReflectMethod) (fn : ObjectId) : Prop :=
  own h r.reflectObject (.str (label op)) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (.reflect op) (label op) (arity op) false

structure Installed (r : Realm) (h : Heap) : Prop where
  global : own h r.globalObject (key "Reflect") = some (Attributes.data {} (.object r.reflectObject))
  tag : own h r.reflectObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Reflect")))
  ordinary : ∃ c, h.objects r.reflectObject = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false
  methods : ∀ op : ReflectMethod, ∃ fn, Link r h op fn

private def identify : Flavor → Option JSString
  | .builtin (.reflect op) => some (label op)
  | _ => none

private theorem identify_exact (found : identify f = some (label op)) : f = .builtin (.reflect op) := by
  unfold identify at found
  split at found
  · rename_i other
    have same := Option.some.inj found
    cases other <;> cases op <;> first | rfl | exact False.elim ((by decide : ¬ _) same)
  · contradiction

private def member (r : Realm) (h : Heap) (op : ReflectMethod) : Bool :=
  let data := own h r.reflectObject (.str (label op))
  match data with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some (label op) ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string (label op))) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt (arity op)))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  decide (own h r.globalObject (key "Reflect") = some (Attributes.data {} (.object r.reflectObject)) ∧
    own h r.reflectObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Reflect")))) &&
  ((h.objects r.reflectObject).any fun c =>
    match c.flavor with
    | .ordinary => decide (c.typedArray.isNone = true ∧ c.base.prototype = some r.objectProto ∧
        c.base.extensible = true ∧ c.callable = false ∧ c.constructor = false)
    | _ => false) &&
  methods.all (member r h)

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨global,tag⟩,c,found,test⟩,all⟩ := ok
  refine ⟨global,tag,?_,?_⟩
  · split at test <;> try contradiction
    simp at test
    exact ⟨c,found,by assumption,test⟩
  intro op
  have checked := List.all_eq_true.mp all op (complete op)
  simp only [member] at checked
  split at checked <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨f,seen,code,callable,rest⟩ := checked
  exact ⟨_,link,f,seen,owners _ _ seen callable,identify_exact code,callable,rest⟩

end Ecma262.Runtime.ReflectAudit

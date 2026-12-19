module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open StandardObjects
open WeakConstructors (Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Method where
  | exponential | fixed | locale | precision | string | value
  deriving DecidableEq

def methods : List Method := [.exponential,.fixed,.locale,.precision,.string,.value]

def label : Method → JSString
  | .exponential => lit "toExponential"
  | .fixed => lit "toFixed"
  | .locale => lit "toLocaleString"
  | .precision => lit "toPrecision"
  | .string => lit "toString"
  | .value => lit "valueOf"

def code : Method → Builtin
  | .exponential => .numberExponential
  | .fixed => .numberFixed
  | .locale => .localeFormat .number
  | .precision => .numberPrecision
  | .string => .numberString
  | .value => .numberValue

def arity : Method → Nat
  | .locale | .value => 0
  | _ => 1

theorem complete (op : Method) : op ∈ methods := by cases op <;> simp [methods]

theorem distinct : methods.length = 6 ∧ (methods.map label).Nodup := by decide +kernel

def Link (r : Realm) (h : Heap) (op : Method) (fn : ObjectId) : Prop :=
  own h r.numberProto (.str (label op)) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (code op) (label op) (arity op) false

structure Installed (r : Realm) (h : Heap) : Prop where
  back : own h r.numberProto (key "constructor") = some (Attributes.data {} (.object r.numberConstructor))
  ordinary : ∃ c, h.objects r.numberProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false ∧ c.primitive = some (.number .zero)
  methods : ∀ op : Method, ∃ fn, Link r h op fn

private def identify : Flavor → Option Method
  | .builtin .numberExponential => some .exponential
  | .builtin .numberFixed => some .fixed
  | .builtin (.localeFormat .number) => some .locale
  | .builtin .numberPrecision => some .precision
  | .builtin .numberString => some .string
  | .builtin .numberValue => some .value
  | _ => none

private theorem identify_exact (found : identify f = some op) : f = .builtin (code op) := by
  unfold identify at found
  split at found <;> cases found <;> rfl

private def member (r : Realm) (h : Heap) (op : Method) : Bool :=
  let data := own h r.numberProto (.str (label op))
  match data with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string (label op))) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt (arity op)))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  decide (own h r.numberProto (key "constructor") = some (Attributes.data {} (.object r.numberConstructor))) &&
  ((h.objects r.numberProto).any fun c =>
    match c.flavor, c.primitive with
    | .ordinary, some (.number n) => decide (c.typedArray.isNone = true ∧ c.base.prototype = some r.objectProto ∧
        c.base.extensible = true ∧ c.callable = false ∧ c.constructor = false ∧ n = .zero)
    | _, _ => false) &&
  methods.all (member r h)

variable {r : Realm} {h : Heap}

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨back,c,found,test⟩,all⟩ := ok
  refine ⟨back,?_,?_⟩
  · split at test <;> try contradiction
    simp at test
    obtain ⟨plain,parent,ext,disabled,ctor,rfl⟩ := test
    exact ⟨c,found,by assumption,plain,parent,ext,disabled,ctor,by assumption⟩
  intro op
  have checked := List.all_eq_true.mp all op (complete op)
  simp only [member] at checked
  split at checked <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨f,seen,code,callable,rest⟩ := checked
  exact ⟨_,link,f,seen,owners _ _ seen callable,identify_exact code,callable,rest⟩

end Ecma262.Runtime.NumberAudit

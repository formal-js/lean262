module

public import Ecma262.Runtime.RealmStages.Remaining
public import Ecma262.Runtime.WeakConstructors.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open RealmStages

theorem intrinsic (r : Realm) :
    Intrinsic.JSON.binding r = (lit "JSON",r.jsonObject) ∧
    Intrinsic.JSON.globalName = some (lit "JSON") ∧ Intrinsic.JSON ∈ Intrinsic.others := by
  refine ⟨rfl,rfl,?_⟩
  decide

inductive Method where
  | isRawJSON | parse | rawJSON | stringify
  deriving DecidableEq

def methods : List Method := [.isRawJSON,.parse,.rawJSON,.stringify]

def code : Method → Builtin
  | .isRawJSON => .jsonIsRaw
  | .parse => .jsonParse
  | .rawJSON => .jsonRaw
  | .stringify => .jsonStringify

def label : Method → JSString
  | .isRawJSON => lit "isRawJSON"
  | .parse => lit "parse"
  | .rawJSON => lit "rawJSON"
  | .stringify => lit "stringify"

def arity : Method → Nat
  | .isRawJSON | .rawJSON => 1
  | .parse => 2
  | .stringify => 3

theorem complete (op : Method) : op ∈ methods := by cases op <;> simp [methods]

theorem distinct : (methods.map label).Nodup := by decide +kernel

theorem installation (r : Realm) :
    (do
      RealmStages.Segment.methods r r.jsonObject (methods.map fun op => (label op,arity op,code op))
      RealmStages.Segment.tag r r.jsonObject (lit "JSON") : Segment r Unit).program =
      installJSON r := jsonPart_eq r

def Link (r : Realm) (h : Heap) (op : Method) (fn : ObjectId) : Prop :=
  own h r.jsonObject (.str (label op)) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (code op) (label op) (arity op) false

structure Installed (r : Realm) (h : Heap) : Prop where
  global : own h r.globalObject (key "JSON") = some (Attributes.data {} (.object r.jsonObject))
  tag : own h r.jsonObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "JSON")))
  ordinary : ∃ c, h.objects r.jsonObject = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false
  methods : ∀ op : Method, ∃ fn, Link r h op fn

private def identify : Flavor → Option Method
  | .builtin .jsonIsRaw => some .isRawJSON
  | .builtin .jsonParse => some .parse
  | .builtin .jsonRaw => some .rawJSON
  | .builtin .jsonStringify => some .stringify
  | _ => none

private theorem identify_exact (found : identify f = some op) : f = .builtin (code op) := by
  unfold identify at found
  split at found <;> cases found <;> rfl

private def member (r : Realm) (h : Heap) (op : Method) : Bool :=
  let data := own h r.jsonObject (.str (label op))
  match data with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string (label op))) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt (arity op)))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  decide (own h r.globalObject (key "JSON") = some (Attributes.data {} (.object r.jsonObject)) ∧
    own h r.jsonObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "JSON")))) &&
  ((h.objects r.jsonObject).any fun c =>
    match c.flavor with
    | .ordinary => decide (c.typedArray.isNone = true ∧ c.base.prototype = some r.objectProto ∧
        c.base.extensible = true ∧ c.callable = false ∧ c.constructor = false)
    | _ => false) &&
  methods.all (member r h)

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : Method} {args : List Value}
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

end Ecma262.Runtime.JSONAudit

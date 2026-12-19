module

public import Ecma262.Runtime.RealmStages.Tables
public import Ecma262.Runtime.WeakConstructors.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open RealmStages

theorem intrinsic (r : Realm) :
    Intrinsic.Atomics.binding r = (lit "Atomics",r.atomicsObject) ∧
    Intrinsic.Atomics.globalName = some (lit "Atomics") ∧ Intrinsic.Atomics ∈ Intrinsic.others := by
  refine ⟨rfl,rfl,?_⟩
  decide

inductive Method where
  | main (op : AtomicMethod)
  | wait | waitAsync | notify
  deriving DecidableEq

def methods : List Method :=
  [.main .add,.main .and,.main .compareExchange,.main .exchange,.main .isLockFree,
   .main .load,.notify,.main .or,.main .pause,.main .store,.main .sub,.wait,.waitAsync,
   .main .xor]

def label : Method → JSString
  | .main .add => lit "add"
  | .main .and => lit "and"
  | .main .compareExchange => lit "compareExchange"
  | .main .exchange => lit "exchange"
  | .main .isLockFree => lit "isLockFree"
  | .main .load => lit "load"
  | .notify => lit "notify"
  | .main .or => lit "or"
  | .main .pause => lit "pause"
  | .main .store => lit "store"
  | .main .sub => lit "sub"
  | .wait => lit "wait"
  | .waitAsync => lit "waitAsync"
  | .main .xor => lit "xor"

def arity : Method → Nat
  | .main .compareExchange | .wait | .waitAsync => 4
  | .main .isLockFree => 1
  | .main .load => 2
  | .main .pause => 0
  | _ => 3

def code : Method → Builtin
  | .main op => .atomics op
  | .wait => .atomicWait false
  | .waitAsync => .atomicWait true
  | .notify => .atomicNotify

theorem complete (op : Method) : op ∈ methods := by
  cases op with
  | main op => cases op <;> simp [methods]
  | _ => simp [methods]

theorem distinct : methods.length = 14 ∧ (methods.map label).Nodup := by decide +kernel

def Link (r : Realm) (h : Heap) (op : Method) (fn : ObjectId) : Prop :=
  own h r.atomicsObject (.str (label op)) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (code op) (label op) (arity op) false

structure Installed (r : Realm) (h : Heap) : Prop where
  global : own h r.globalObject (key "Atomics") = some (Attributes.data {} (.object r.atomicsObject))
  tag : own h r.atomicsObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Atomics")))
  ordinary : ∃ c, h.objects r.atomicsObject = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false
  methods : ∀ op : Method, ∃ fn, Link r h op fn

private def identify : Flavor → Option Method
  | .builtin (.atomics op) => some (.main op)
  | .builtin (.atomicWait true) => some .waitAsync
  | .builtin (.atomicWait false) => some .wait
  | .builtin .atomicNotify => some .notify
  | _ => none

private theorem identify_exact (found : identify f = some op) : f = .builtin (code op) := by
  unfold identify at found
  split at found <;> cases found <;> rfl

private def member (r : Realm) (h : Heap) (op : Method) : Bool :=
  let data := own h r.atomicsObject (.str (label op))
  match data with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string (label op))) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt (arity op)))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  decide (own h r.globalObject (key "Atomics") = some (Attributes.data {} (.object r.atomicsObject)) ∧
    own h r.atomicsObject (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Atomics")))) &&
  ((h.objects r.atomicsObject).any fun c =>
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

end Ecma262.Runtime.AtomicsAudit

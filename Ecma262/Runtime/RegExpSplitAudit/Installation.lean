module

public import Ecma262.Runtime.RegExpSplitAudit.Algorithm
public import Ecma262.Runtime.StringAudit.Dispatch
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.RegExpInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords StandardObjects WeakConstructors
open TemplateAudit (Exact)
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r initial : Realm} {h z : Heap} {fn obj : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv bound : Value} {args : List Value} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

structure Link (r : Realm) (h : Heap) (fn : ObjectId) : Prop where
  proto : ∃ p, h.objects r.regExpProto = some p ∧ p.flavor = .ordinary ∧ p.typedArray = none ∧
    p.base.own (.sym r.splitSymbol) = some (Attributes.data {} (.object fn))
  code : Entry r h fn (.regExpMethod .split) (lit "[Symbol.split]") 2 false

def Installed (r : Realm) (h : Heap) := ∃ fn, Link r h fn

private def ordinary : Flavor → Bool
  | .ordinary => true
  | _ => false

private def symbolSplit : Flavor → Bool
  | .builtin (.regExpMethod .split) => true
  | _ => false

def verify (r : Realm) (h : Heap) : Bool :=
  (h.objects r.regExpProto).any fun p =>
    ordinary p.flavor && p.typedArray.isNone &&
    match p.base.own (.sym r.splitSymbol) with
    | some ⟨.data (.object fn) true,false,true⟩ =>
      (h.objects fn).any fun c => symbolSplit c.flavor &&
        decide (c.callable = true ∧ c.constructor = false ∧
          c.base.prototype = some r.functionProto ∧
          c.base.own (key "name") = some (metadata (.string (lit "[Symbol.split]"))) ∧
          c.base.own lengthKey = some (metadata (.number (.ofInt 2))))
    | _ => false

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  cases proto : h.objects r.regExpProto with
  | none => simp [verify,proto] at ok
  | some p =>
    simp only [verify,proto,Option.any_some,Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨tag,typed⟩,link⟩ := ok
    have flavor : p.flavor = .ordinary := by unfold ordinary at tag; split at tag <;> simp_all only [Bool.false_eq_true]
    split at link <;> try contradiction
    rename_i fn prop
    cases entry : h.objects fn with
    | none => simp [entry] at link
    | some c =>
      simp only [entry,Option.any_some,Bool.and_eq_true_iff,decide_eq_true_eq] at link
      obtain ⟨op,callable,code⟩ := link
      refine ⟨fn,⟨p,proto,flavor,typed,prop⟩,c,entry,owners _ _ entry callable,?_,callable,code⟩
      unfold symbolSplit at op
      split at op <;> first | assumption | contradiction

theorem Link.lookup (link : Link r h fn) (receiver : Value) :
    Exact dispatch h (invoke r.regExpProto (.get (.sym r.splitSymbol) receiver)) h (.object fn) := by
  obtain ⟨p,found,tag,typed,prop⟩ := link.proto
  apply ProxyAudit.exact_data found _ prop
  simp [ecmaDispatch,runtimeDispatch,tag,typed,objectDispatch,ordinaryBody]

structure Inherits (r : Realm) (h : Heap) (obj : ObjectId) : Prop where
  base : ∃ c, h.objects obj = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.own (.sym r.splitSymbol) = none ∧ c.base.prototype = some r.regExpProto

theorem initialized {src mods : JSString} {tree : Grammar.Node}
    (actual : h.objects obj = some (RegExpInstances.reset (RegExpInstances.install
      (RegExpInstances.allocated r.regExpProto) r src mods tree))) :
    Inherits r h obj := by
  exact ⟨_,actual,rfl,rfl,rfl,rfl⟩

theorem Link.inherited (link : Link r h fn) (reg : Inherits r h obj) :
    Exact dispatch h (invoke obj (.get (.sym r.splitSymbol) (.object obj))) h (.object fn) := by
  obtain ⟨cell,found,tag,typed,absent,proto⟩ := reg.base
  have route := fun {α} (m : Method α) =>
    RegExpInstances.ecma initial opts host policy h.contexts obj cell m tag typed
  have own : Exact dispatch h (invoke obj (.own (.sym r.splitSymbol))) h none := by
    intro last result
    rw [StringInstances.invoke_iff found (p := .done none) (by rw [route,ordinaryBody,absent])]
    exact ArrayInstances.done_iff
  have parent : Exact dispatch h (invoke obj .getProto) h (some r.regExpProto) := by
    intro last result
    rw [StringInstances.invoke_iff found (p := .done _) (by rw [route,ordinaryBody,proto])]
    exact ArrayInstances.done_iff
  intro last result
  rw [StringInstances.invoke_iff found (p := ordinaryGet _ _ _) (route _)]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind own,ProxyAudit.exact_bind parent]
  exact link.lookup _ last result

end Ecma262.Runtime.RegExpSplitAudit

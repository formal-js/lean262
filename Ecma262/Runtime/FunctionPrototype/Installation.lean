module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionPrototype
open StandardObjects WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

inductive Op where
  | apply | bind | call | hasInstance | display
  deriving DecidableEq

def Op.all := [Op.apply,.bind,.call,.hasInstance,.display]

def Op.code : Op → Builtin
  | .apply => .functionApply
  | .bind => .functionBind
  | .call => .functionCall
  | .hasInstance => .functionHasInstance
  | .display => .functionString

def Op.label : Op → JSString
  | .apply => lit "apply"
  | .bind => lit "bind"
  | .call => lit "call"
  | .hasInstance => lit "[Symbol.hasInstance]"
  | .display => lit "toString"

def Op.key (op : Op) (r : Realm) : Key :=
  if op = .hasInstance then .sym r.hasInstanceSymbol else .str op.label

def Op.arity : Op → Nat
  | .apply => 2
  | .display => 0
  | _ => 1

def Op.field (op : Op) (fn : ObjectId) : Property :=
  let mutable := decide (op ≠ Op.hasInstance)
  ⟨.data (.object fn) mutable,false,mutable⟩

def Link (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) :=
  own h r.functionProto (op.key r) = some (op.field fn) ∧
    Entry r h fn op.code op.label op.arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  prototype : ∃ c, h.objects r.functionProto = some c ∧ c.flavor = .builtin .functionProto ∧
    c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some r.objectProto ∧
    c.base.own (key "name") = some (metadata (.string JSString.empty)) ∧
    c.base.own lengthKey = some (metadata (.number .zero))
  constructor : own h r.functionProto (key "constructor") =
    some (Attributes.data {} (.object r.functionConstructor))
  methods : ∀ op, ∃ fn, Link r h op fn

private def tag : Flavor → Option Op
  | .builtin .functionApply => some .apply
  | .builtin .functionBind => some .bind
  | .builtin .functionCall => some .call
  | .builtin .functionHasInstance => some .hasInstance
  | .builtin .functionString => some .display
  | _ => none

private theorem tag_eq (ok : tag f = some op) : f = .builtin op.code := by
  unfold tag at ok
  split at ok <;> cases ok <;> rfl

private def member (r : Realm) (h : Heap) (op : Op) : Bool :=
  match own h r.functionProto (op.key r) with
  | some ⟨.data (.object fn) w,false,k⟩ =>
    decide (w = decide (op ≠ Op.hasInstance) ∧ k = decide (op ≠ Op.hasInstance)) &&
    (h.objects fn).any fun (c : Cell) =>
      decide (tag c.flavor = some op ∧ c.callable = true ∧ c.constructor = false ∧
        c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string op.label)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  ((h.objects r.functionProto).any fun c =>
    match c.flavor with
    | .builtin .functionProto =>
      decide (c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some r.objectProto ∧
        c.base.own (key "name") = some (metadata (.string JSString.empty)) ∧
        c.base.own lengthKey = some (metadata (.number .zero)))
    | _ => false) &&
  decide (own h r.functionProto (key "constructor") =
    some (Attributes.data {} (.object r.functionConstructor))) &&
  Op.all.all (member r h)

variable {r : Realm} {h : Heap}

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨c,found,test⟩,ctor⟩,all⟩ := ok
  refine ⟨?_,ctor,?_⟩
  · split at test <;> try contradiction
    exact ⟨_,found,by assumption,of_decide_eq_true test⟩
  intro op
  have pass := List.all_eq_true.mp all op (by cases op <;> decide)
  unfold member at pass
  split at pass <;> try contradiction
  rename_i fn w k desc
  simp only [Option.any_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at pass
  obtain ⟨⟨rfl,rfl⟩,f,seen,code,callable,rest⟩ := pass
  exact ⟨_,desc,f,seen,owners _ _ seen callable,tag_eq code,callable,rest⟩

end Ecma262.Runtime.FunctionPrototype

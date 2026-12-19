module

public import Ecma262.Runtime.WeakConstructors.Installation
public import Ecma262.Runtime.FundamentalConstructors.Realm
public import Ecma262.Runtime.RealmStages.Remaining

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

inductive Op | toString | valueOf
  deriving DecidableEq

def Op.code : Op → Builtin
  | .toString => .booleanString
  | .valueOf => .booleanValue

def Op.name : Op → JSString
  | .toString => lit "toString"
  | .valueOf => lit "valueOf"

def Link (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) : Prop :=
  own h r.booleanProto (.str op.name) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn op.code op.name 0 false ∧
  ∃ c, h.objects fn = some c ∧ c.initialName = some op.name ∧
    c.base.extensible = true ∧ c.base.order = [lengthKey,key "name"]

structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : FundamentalConstructors.Installed r h .boolean
  prototype : ∃ c, h.objects r.booleanProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.primitive = some (.boolean false) ∧ c.undefinedSlots = [] ∧
    c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.callable = false ∧ c.constructor = false ∧
    c.base.order = [key "constructor",key "toString",key "valueOf"]
  methods : ∀ op, ∃ fn, Link r h op fn

private def identify : Flavor → Option Op
  | .builtin .booleanString => some .toString
  | .builtin .booleanValue => some .valueOf
  | _ => none

private theorem identify_exact {op : Op} (found : identify f = some op) :
    f = .builtin op.code := by
  unfold identify at found
  split at found <;> cases found <;> rfl

private def member (r : Realm) (h : Heap) (op : Op) : Bool :=
  match own h r.booleanProto (.str op.name) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string op.name)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt 0))) ∧
        c.initialName = some op.name ∧ c.base.extensible = true ∧
        c.base.order = [lengthKey,key "name"])
  | _ => false

def verify (r : Realm) (h : Heap) : Bool :=
  FundamentalConstructors.verify r h &&
  ((h.objects r.booleanProto).any fun c =>
    match c.flavor,c.primitive with
    | .ordinary,some (.boolean false) => decide (c.typedArray.isNone = true ∧
        c.undefinedSlots = [] ∧ c.base.prototype = some r.objectProto ∧
        c.base.extensible = true ∧ c.callable = false ∧ c.constructor = false ∧
        c.base.order = [key "constructor",key "toString",key "valueOf"])
    | _,_ => false) &&
  [Op.toString,.valueOf].all (member r h)

theorem sound {r : Realm} {h : Heap} (owners : RealmAudit.Index.AllOwned r h)
    (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,Option.any_eq_true] at ok
  obtain ⟨⟨ctor,c,found,test⟩,all⟩ := ok
  refine ⟨FundamentalConstructors.sound owners ctor _,?_,?_⟩
  · split at test <;> try contradiction
    simp at test
    exact ⟨c,found,by assumption,test.1,by assumption,test.2⟩
  intro op
  have checked := List.all_eq_true.mp all op (by cases op <;> decide)
  simp only [member] at checked
  split at checked <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨f,seen,code,callable,ctor,proto,name,len,extras⟩ := checked
  exact ⟨_,link,⟨f,seen,owners _ _ seen callable,identify_exact code,callable,ctor,proto,name,len⟩,
    f,seen,extras⟩

open RealmStages in
theorem installer (r : Realm) :
    (booleanPart r).program = installBoolean r ∧
    Intrinsic.Boolean.binding r = (lit "Boolean",r.booleanConstructor) :=
  ⟨booleanPart_eq r,rfl⟩

theorem Installed.links {r : Realm} {h : Heap} (ins : Installed r h) :
    own h r.globalObject (key "Boolean") = some (Attributes.data {} (.object r.booleanConstructor)) ∧
    own h r.booleanConstructor (key "prototype") = some (constant.data (.object r.booleanProto)) ∧
    own h r.booleanProto (key "constructor") = some (Attributes.data {} (.object r.booleanConstructor)) := by
  obtain ⟨c,live,_,_,_,_,_,_,_,_,_,proto,ctor,global⟩ := ins.ctor.present
  refine ⟨global,?_,ctor⟩
  change h.objects r.booleanConstructor = some c at live
  rw [own,live]
  exact proto

end Ecma262.Runtime.BooleanAudit

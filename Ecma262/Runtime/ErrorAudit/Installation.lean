module

public import Ecma262.Runtime.ErrorFamilies
public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open StandardObjects
open WeakConstructors (Entry)
open ErrorFamilies (Properties ctorParent protoParent)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Op where
  | isError | display
  deriving DecidableEq

def Op.name : Op → JSString
  | .isError => lit "isError"
  | .display => lit "toString"

def Op.code : Op → Builtin
  | .isError => .errorIsError
  | .display => .errorString

def Op.arity : Op → Nat
  | .isError => 1
  | .display => 0

def Op.target (r : Realm) : Op → ObjectId
  | .isError => r.errorConstructor .base
  | .display => r.errorProto .base

def Link (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) :=
  own h (op.target r) (.str op.name) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn op.code op.name op.arity false

/-- The two methods, all nine constructor/prototype pairs, and the
global properties are present in a single completed realm heap. -/
structure Installed (r : Realm) (h : Heap) : Prop where
  family : ∀ k, Properties r h k
  global : ∀ k, own h r.globalObject (.str k.name) =
    some (Attributes.data {} (.object (r.errorConstructor k)))
  methods : ∀ op, ∃ fn, Link r h op fn

private def family (r : Realm) (h : Heap) (k : ErrorKind) : Bool :=
  let fn := r.errorConstructor k
  let p := r.errorProto k
  decide (own h r.globalObject (.str k.name) = some (Attributes.data {} (.object fn)) ∧
      own h fn (key "name") = some (metadata (.string k.name)) ∧
      own h fn lengthKey = some (metadata (.number (Number.ofInt k.arity))) ∧
      own h fn (key "prototype") = some (constant.data (.object p)) ∧
      own h p (key "constructor") = some (Attributes.data {} (.object fn)) ∧
      own h p (key "message") = some (Attributes.data {} (.string JSString.empty)) ∧
      own h p (key "name") = some (Attributes.data {} (.string k.name))) &&
  ((h.objects fn).any fun c => match c.flavor with
    | .builtin (.errorCtor kind) => decide (kind = k ∧ c.base.prototype = some (ctorParent r k) ∧
        c.callable = true ∧ c.constructor = true ∧ c.hasErrorData = false)
    | _ => false) &&
  ((h.objects p).any fun c => match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some (protoParent r k) ∧
        c.base.extensible = true ∧ c.hasErrorData = false)
    | _ => false)

private def selected : Flavor → Option Op
  | .builtin .errorIsError => some .isError
  | .builtin .errorString => some .display
  | _ => none

private def idOf : Property → Option ObjectId
  | ⟨.data (.object fn) _,_,_⟩ => some fn
  | _ => none

private def methodAt (r : Realm) (h : Heap) (op : Op) : Bool :=
  let prop := own h (op.target r) (.str op.name)
  (prop.bind idOf).any fun fn =>
    decide (prop = some (Attributes.data {} (.object fn))) &&
    (h.objects fn).any fun c => decide (selected c.flavor = some op ∧
      c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
      c.base.own (key "name") = some (metadata (.string op.name)) ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))

def verify (r : Realm) (h : Heap) : Bool :=
  errorKinds.all (family r h) && methodAt r h .isError && methodAt r h .display

variable {r : Realm} {h : Heap} {op : Op} {k : ErrorKind}

private theorem family_ok (owners : RealmAudit.Index.AllOwned r h)
    (ok : family r h k = true) :
    own h r.globalObject (.str k.name) = some (Attributes.data {} (.object (r.errorConstructor k))) ∧
    Properties r h k := by
  simp only [family,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨global,name,len,link,back,msg,label⟩,c,fn,ctor⟩,p,seen,proto⟩ := ok
  split at ctor <;> try contradiction
  simp only [decide_eq_true_eq] at ctor
  obtain ⟨rfl,parent,canCall,rest⟩ := ctor
  split at proto <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at proto
  exact ⟨global,name,len,link,back,msg,label,⟨_,fn,by assumption,parent,
    owners _ _ fn canCall,canCall,rest⟩,⟨_,seen,by assumption,proto⟩⟩

private theorem method_ok (owners : RealmAudit.Index.AllOwned r h)
    (ok : methodAt r h op = true) : ∃ fn, Link r h op fn := by
  simp only [methodAt,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨fn,_,desc,c,seen,tag,yes,rest⟩ := ok
  refine ⟨fn,desc,c,seen,owners _ _ seen yes,?_,yes,rest⟩
  unfold selected at tag
  split at tag <;> cases tag <;> assumption

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ok
  have row (k : ErrorKind) := family_ok owners (ok.1.1 k (ErrorFamilies.listed _))
  refine ⟨fun k => (row k).2,fun k => (row k).1,?_⟩
  rintro (_|_)
  · exact method_ok owners ok.1.2
  · exact method_ok owners ok.2

end Ecma262.Runtime.ErrorAudit

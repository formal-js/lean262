module

public import Ecma262.Runtime.RegExpPublic.Members

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpPublic
open StandardObjects WeakConstructors

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

deriving instance DecidableEq for RegExpMethod

private inductive Tag
  | ctor | species | method (op : RegExpMethod)
  deriving DecidableEq

private def identify : Builtin → Option Tag
  | .regExpCtor => some .ctor
  | .species => some .species
  | .regExpMethod op => some (.method op)
  | _ => none

private def marker : Flavor → Option Tag
  | .builtin b => identify b
  | _ => none

private theorem exactTag (eq : marker f = identify b) (has : (identify b).isSome) :
    f = .builtin b := by
  unfold marker at eq
  split at eq
  · rename_i op
    unfold identify at eq has
    split at has <;> first | contradiction | (split at eq <;> simp_all)
  · rw [←eq] at has; contradiction

private def entry (r : Realm) (h : Heap) (o : ObjectId) (b : Builtin)
    (name : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => (identify b).isSome && decide (marker c.flavor = identify b ∧
    c.callable = true ∧ c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def readFn : Property → Option ObjectId
  | ⟨.data (.object o) _,_,_⟩ | ⟨.accessor (some o) _,_,_⟩ => some o
  | _ => none

private def member (r : Realm) (h : Heap) (m : Member) : Bool :=
  let prop := own h (m.target r) (m.position r)
  if m.active r then
    (prop.bind readFn).any fun fn =>
      decide (prop = some (m.descriptor fn)) && entry r h fn m.code m.name m.arity false
  else prop.isNone

private def ordinary (h : Heap) (o parent : ObjectId) : Bool :=
  (h.objects o).any fun c => match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some parent ∧
        c.base.extensible = true ∧ c.regExpMatcher = false ∧
        c.callable = false ∧ c.constructor = false ∧ c.undefinedSlots = [])
    | _ => false

def verify (r : Realm) (h : Heap) : Bool :=
  entry r h r.regExpConstructor .regExpCtor (lit "RegExp") 2 true &&
  decide (own h r.globalObject (key "RegExp") = some (Attributes.data {} (.object r.regExpConstructor)) ∧
    own h r.regExpConstructor (key "prototype") = some (constant.data (.object r.regExpProto)) ∧
    own h r.regExpProto (key "constructor") = some (Attributes.data {} (.object r.regExpConstructor)) ∧
    own h r.regExpStringIteratorProto (.sym r.tagSymbol) =
      some (readOnly.data (.string (lit "RegExp String Iterator")))) &&
  ordinary h r.regExpProto r.objectProto &&
  ordinary h r.regExpStringIteratorProto r.iteratorProto &&
  Member.all.all (member r h)

variable {r : Realm} {h : Heap}

private theorem checked (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o b name arity ctor = true) : Entry r h o b name arity ctor := by
  simp only [entry,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,found,has,tag,callable,rest⟩ := ok
  exact ⟨c,found,owners _ _ found callable,exactTag tag has,callable,rest⟩

private theorem checkedProto (ok : ordinary h o parent = true) : OrdinaryProto h o parent := by
  simp only [ordinary,Option.any_eq_true] at ok
  obtain ⟨c,found,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  exact ⟨c,found,by assumption,ok⟩

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ctor,global,forward,backward,tag⟩,p⟩,iter⟩,rows⟩ := ok
  refine ⟨checked owners ctor,global,forward,backward,checkedProto p,checkedProto iter,tag,?_,?_⟩
  · intro m active
    have result := List.all_eq_true.mp rows m m.complete
    simp only [member,active,ite_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at result
    obtain ⟨fn,_,desc,hit⟩ := result
    exact ⟨fn,desc,checked owners hit⟩
  · intro off
    have result := List.all_eq_true.mp rows .compile (Member.complete _)
    simpa [member,Member.active,off,Member.position,Member.target,Member.name,key] using result

end Ecma262.Runtime.RegExpPublic

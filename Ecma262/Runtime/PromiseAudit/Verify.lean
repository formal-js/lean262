module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Tag
  | make | getter | method (op : PromiseMethod) | combine (op : Combinator)
  deriving DecidableEq

def Tag.code : Tag → Builtin
  | .make => .promiseCtor
  | .getter => .species
  | .method op => .promiseMethod op
  | .combine op => .promiseCombine op

private def marker : Flavor → Option Tag
  | .builtin .promiseCtor => some .make
  | .builtin .species => some .getter
  | .builtin (.promiseMethod op) => some (.method op)
  | .builtin (.promiseCombine op) => some (.combine op)
  | _ => none

def statics : List (JSString × Nat × Tag) :=
  [(lit "all",1,.combine .all),(lit "allSettled",1,.combine .allSettled),
   (lit "any",1,.combine .any),(lit "race",1,.combine .race),(lit "reject",1,.method .reject),
   (lit "resolve",1,.method .resolve),(lit "try",1,.method .tryCall),
   (lit "withResolvers",0,.method .withResolvers)]

def methods : List (JSString × Nat × Tag) :=
  [(lit "catch",1,.method .catchError),(lit "finally",1,.method .finallyDo),
   (lit "then",2,.method .thenDo)]

structure Entry (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (name : JSString) (arity : Nat) (ctor : Bool) : Prop where
  live : ∃ c, h.objects o = some c ∧ c.realm = some r ∧ c.flavor = .builtin op ∧
    c.callable = true ∧ c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))) ∧ c.promise = none

def Table (r : Realm) (h : Heap) (target : ObjectId) (rows : List (JSString × Nat × Tag)) :=
  ∀ row ∈ rows, ∃ o, own h target (.str row.1) = some (Attributes.data {} (.object o)) ∧
    Entry r h o row.2.2.code row.1 row.2.1 false

/-- Final heap certificate. The anonymous identities are recovered by
reading the live properties, with no address convention for the allocator. -/
structure Record (r : Realm) (h : Heap) : Prop where
  ctor : Entry r h r.promiseConstructor .promiseCtor (lit "Promise") 1 true
  global : own h r.globalObject (key "Promise") = some (Attributes.data {} (.object r.promiseConstructor))
  forward : own h r.promiseConstructor (key "prototype") = some (constant.data (.object r.promiseProto))
  backward : own h r.promiseProto (key "constructor") =
    some (Attributes.data {} (.object r.promiseConstructor))
  tag : own h r.promiseProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Promise")))
  ordinary : ∃ c, h.objects r.promiseProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.promise = none ∧ c.undefinedSlots = []
  species : ∃ o, own h r.promiseConstructor (.sym r.speciesSymbol) =
      some ⟨.accessor (some o) none,false,true⟩ ∧
    Entry r h o .species (lit "get [Symbol.species]") 0 false
  staticsAt : Table r h r.promiseConstructor statics
  methodsAt : Table r h r.promiseProto methods

private def entry (r : Realm) (h : Heap) (o : ObjectId) (op : Tag)
    (name : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => c.promise.isNone && decide (marker c.flavor = some op ∧
    c.callable = true ∧ c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def member (r : Realm) (h : Heap) (target : ObjectId) (row : JSString × Nat × Tag) :=
  match own h target (.str row.1) with
  | some ⟨.data (.object o) true,false,true⟩ => entry r h o row.2.2 row.1 row.2.1 false
  | _ => false

private def accessor (r : Realm) (h : Heap) :=
  match own h r.promiseConstructor (.sym r.speciesSymbol) with
  | some ⟨.accessor (some o) none,false,true⟩ =>
    entry r h o .getter (lit "get [Symbol.species]") 0 false
  | _ => false

def verify (r : Realm) (h : Heap) : Bool :=
  entry r h r.promiseConstructor .make (lit "Promise") 1 true &&
  decide (own h r.globalObject (key "Promise") = some (Attributes.data {} (.object r.promiseConstructor)) ∧
    own h r.promiseConstructor (key "prototype") = some (constant.data (.object r.promiseProto)) ∧
    own h r.promiseProto (key "constructor") = some (Attributes.data {} (.object r.promiseConstructor)) ∧
    own h r.promiseProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Promise")))) &&
  ((h.objects r.promiseProto).any fun c =>
    match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
        c.base.extensible && c.promise.isNone && c.undefinedSlots.isEmpty
    | _ => false) &&
  accessor r h && statics.all (member r h r.promiseConstructor) && methods.all (member r h r.promiseProto)

variable {r : Realm} {h : Heap}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o op name arity ctor = true) :
    Entry r h o op.code name arity ctor := by
  cases found : h.objects o with
  | none => simp [entry,found] at ok
  | some c =>
    simp only [entry,found,Option.any_some,decide_eq_true_eq,Bool.and_eq_true_iff,
      Option.isNone_iff_eq_none] at ok
    obtain ⟨absent,mark,callable,make,parent,n,len⟩ := ok
    refine ⟨c,found,owners _ _ found callable,?_,callable,make,parent,n,len,absent⟩
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

private theorem table_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : List.all rows (member r h obj) = true) : Table r h obj rows := by
  intro row mem
  have yes := List.all_eq_true.mp ok row mem
  unfold member at yes
  split at yes <;> try contradiction
  exact ⟨_,by assumption,entry_sound owners yes⟩

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Record r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ctor,global,forward,backward,tag⟩,ordinary⟩,getter⟩,stat⟩,pro⟩ := ok
  refine ⟨entry_sound owners ctor,global,forward,backward,tag,?_,?_,
    table_sound owners stat,table_sound owners pro⟩
  · cases found : h.objects r.promiseProto with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some] at ordinary
      split at ordinary <;> try contradiction
      simp at ordinary
      exact ⟨c,rfl,by assumption,ordinary.1.1.1.1,ordinary.1.1.1.2,
        ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · unfold accessor at getter
    split at getter <;> try contradiction
    exact ⟨_,by assumption,entry_sound owners getter⟩

end Ecma262.Runtime.PromiseAudit

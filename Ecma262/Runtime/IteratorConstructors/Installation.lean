module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open StandardObjects
open WeakConstructors (Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

inductive Code where
  | ctor | identity | helperNext | helperReturn
  | eager (op : IteratorEagerMethod)
  | lazy (op : IteratorLazyMethod)
  | zip (keyed : Bool)
  | async (op : AsyncIteratorMethod)
  deriving DecidableEq

def Code.builtin : Code → Builtin
  | .ctor => .iteratorCtor
  | .identity => .iteratorIdentity
  | .helperNext => .helperNext
  | .helperReturn => .helperReturn
  | .eager op => .iteratorEager op
  | .lazy op => .iteratorLazy op
  | .zip keyed => .iteratorZip keyed
  | .async op => .asyncIterator op

private def marker : Flavor → Option Code
  | .builtin .iteratorCtor => some .ctor
  | .builtin .iteratorIdentity => some .identity
  | .builtin .helperNext => some .helperNext
  | .builtin .helperReturn => some .helperReturn
  | .builtin (.iteratorEager op) => some (.eager op)
  | .builtin (.iteratorLazy op) => some (.lazy op)
  | .builtin (.iteratorZip keyed) => some (.zip keyed)
  | .builtin (.asyncIterator op) => some (.async op)
  | _ => none

inductive Site where
  | constructor | iterator | helper | wrapper | asyncIterator | fromSync
  deriving DecidableEq

def Site.target (r : Realm) : Site → ObjectId
  | .constructor => r.iteratorConstructor
  | .iterator => r.iteratorProto
  | .helper => r.iteratorHelperProto
  | .wrapper => r.wrapForValidIteratorProto
  | .asyncIterator => r.asyncIteratorProto
  | .fromSync => r.asyncFromSyncIteratorProto

structure Method where
  site : Site
  prop : Key
  name : JSString
  arity : Nat
  code : Code

def named (site : Site) (name : JSString) (arity : Nat) (code : Code) : Method :=
  ⟨site,.str name,name,arity,code⟩

/-- Public method positions, including the internal helper and wrapper
prototypes. This list is independent of the installer tables. -/
def catalog (r : Realm) : List Method := [
  named .constructor (lit "concat") 0 (.lazy .concat),
  named .constructor (lit "from") 1 (.eager .fromSource),
  named .constructor (lit "zip") 1 (.zip false),
  named .constructor (lit "zipKeyed") 1 (.zip true),
  named .iterator (lit "chunks") 1 (.lazy .chunks),
  named .iterator (lit "drop") 1 (.lazy .drop),
  named .iterator (lit "every") 1 (.eager .every),
  named .iterator (lit "filter") 1 (.lazy .filter),
  named .iterator (lit "find") 1 (.eager .find),
  named .iterator (lit "flatMap") 1 (.lazy .flatMap),
  named .iterator (lit "forEach") 1 (.eager .forEach),
  named .iterator (lit "includes") 1 (.eager .includes),
  named .iterator (lit "join") 1 (.eager .join),
  named .iterator (lit "map") 1 (.lazy .map),
  named .iterator (lit "reduce") 1 (.eager .reduce),
  named .iterator (lit "some") 1 (.eager .some),
  named .iterator (lit "take") 1 (.lazy .take),
  named .iterator (lit "toArray") 0 (.eager .toArray),
  named .iterator (lit "windows") 1 (.lazy .windows),
  ⟨.iterator,.sym r.disposeSymbol,lit "[Symbol.dispose]",0,.eager .dispose⟩,
  ⟨.iterator,.sym r.iteratorSymbol,lit "[Symbol.iterator]",0,.identity⟩,
  named .helper (lit "next") 0 .helperNext,
  named .helper (lit "return") 0 .helperReturn,
  named .wrapper (lit "next") 0 (.eager .wrapNext),
  named .wrapper (lit "return") 0 (.eager .wrapReturn),
  ⟨.asyncIterator,.sym r.asyncDisposeSymbol,lit "[Symbol.asyncDispose]",0,.async .dispose⟩,
  ⟨.asyncIterator,.sym r.asyncIteratorSymbol,lit "[Symbol.asyncIterator]",0,.async .identity⟩,
  named .fromSync (lit "next") 0 (.async .next),
  named .fromSync (lit "return") 0 (.async .returnValue),
  named .fromSync (lit "throw") 0 (.async .throwValue)]

inductive Access where
  | constructor | tag
  deriving DecidableEq

namespace Access
def prop (r : Realm) : Access → Key
  | .constructor => key "constructor"
  | .tag => .sym r.tagSymbol

def getter : Access → IteratorEagerMethod
  | .constructor => .getConstructor
  | .tag => .getTag

def setter : Access → IteratorEagerMethod
  | .constructor => .setConstructor
  | .tag => .setTag

def getName : Access → JSString
  | .constructor => lit "get constructor"
  | .tag => lit "get [Symbol.toStringTag]"

def setName : Access → JSString
  | .constructor => lit "set constructor"
  | .tag => lit "set [Symbol.toStringTag]"

def value (r : Realm) : Access → Value
  | .constructor => .object r.iteratorConstructor
  | .tag => .string (lit "Iterator")
end Access

def hierarchy (r : Realm) : List (ObjectId × ObjectId) :=
  [(r.iteratorProto,r.objectProto),(r.asyncIteratorProto,r.objectProto),
   (r.iteratorHelperProto,r.iteratorProto),(r.wrapForValidIteratorProto,r.iteratorProto),
   (r.asyncFromSyncIteratorProto,r.asyncIteratorProto)]

structure Plain (h : Heap) (o parent : ObjectId) : Prop where
  live : ∃ c, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.prototype = some parent ∧ c.helper = none ∧ c.wrappedIterator = none ∧
    c.syncIterator = none ∧ c.undefinedSlots = []

structure Linked (r : Realm) (h : Heap) (m : Method) (fn : ObjectId) : Prop where
  descriptor : own h (m.site.target r) m.prop = some (Attributes.data {} (.object fn))
  entry : Entry r h fn m.code.builtin m.name m.arity false

structure Pair (r : Realm) (h : Heap) (a : Access) (g s : ObjectId) : Prop where
  descriptor : own h r.iteratorProto (a.prop r) = some ⟨.accessor (some g) (some s),false,true⟩
  getter : Entry r h g (.iteratorEager a.getter) a.getName 0 false
  setter : Entry r h s (.iteratorEager a.setter) a.setName 1 false

structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : Entry r h r.iteratorConstructor .iteratorCtor (lit "Iterator") 0 true
  global : own h r.globalObject (key "Iterator") =
    some (Attributes.data {} (.object r.iteratorConstructor))
  forward : own h r.iteratorConstructor (key "prototype") =
    some (constant.data (.object r.iteratorProto))
  helperTag : own h r.iteratorHelperProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "Iterator Helper")))
  noAsyncGlobal : own h r.globalObject (key "AsyncIterator") = none
  noAsyncCtor : own h r.asyncIteratorProto (key "constructor") = none
  parents : ∀ p ∈ hierarchy r, Plain h p.1 p.2
  methods : ∀ m ∈ catalog r, ∃ fn, Linked r h m fn
  access : ∀ a, ∃ g s, Pair r h a g s

private def entry (r : Realm) (h : Heap) (o : ObjectId) (code : Code)
    (name : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => decide (marker c.flavor = some code ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def linked (r : Realm) (h : Heap) (m : Method) :=
  match own h (m.site.target r) m.prop with
  | some ⟨.data (.object fn) true,false,true⟩ => entry r h fn m.code m.name m.arity false
  | _ => false

private def paired (r : Realm) (h : Heap) (a : Access) :=
  match own h r.iteratorProto (a.prop r) with
  | some ⟨.accessor (some g) (some s),false,true⟩ =>
    entry r h g (.eager a.getter) a.getName 0 false && entry r h s (.eager a.setter) a.setName 1 false
  | _ => false

private def plain (h : Heap) (p : ObjectId × ObjectId) :=
  (h.objects p.1).any fun c =>
    match c.flavor with
    | .ordinary => decide (c.base.prototype = some p.2 ∧ c.undefinedSlots = []) &&
      c.typedArray.isNone && c.helper.isNone && c.wrappedIterator.isNone && c.syncIterator.isNone
    | _ => false

def verify (r : Realm) (h : Heap) :=
  entry r h r.iteratorConstructor .ctor (lit "Iterator") 0 true &&
  decide (own h r.globalObject (key "Iterator") =
      some (Attributes.data {} (.object r.iteratorConstructor)) ∧
    own h r.iteratorConstructor (key "prototype") = some (constant.data (.object r.iteratorProto)) ∧
    own h r.iteratorHelperProto (.sym r.tagSymbol) =
      some (readOnly.data (.string (lit "Iterator Helper"))) ∧
    own h r.globalObject (key "AsyncIterator") = none ∧
    own h r.asyncIteratorProto (key "constructor") = none) &&
  (hierarchy r).all (plain h) && (catalog r).all (linked r h) &&
  [Access.constructor,.tag].all (paired r h)

variable {r : Realm} {h : Heap}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o code name n ctor = true) : Entry r h o code.builtin name n ctor := by
  unfold entry at ok
  cases found : h.objects o with
  | none => simp [found] at ok
  | some c =>
    simp only [found,Option.any_some,decide_eq_true_eq] at ok
    obtain ⟨mark,callable,rest⟩ := ok
    refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

private theorem plain_sound (ok : plain h p = true) : Plain h p.1 p.2 := by
  unfold plain at ok
  cases found : h.objects p.1 with
  | none => simp [found] at ok
  | some c =>
    simp only [found,Option.any_some] at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,
      Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨parent,extra⟩,typed⟩,helper⟩,wrapper⟩,sync⟩ := ok
    exact ⟨c,found,by assumption,typed,parent,helper,wrapper,sync,extra⟩

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨ctor,global,forward,tag,noGlobal,noCtor⟩,parents⟩,methods⟩,access⟩ := ok
  refine ⟨entry_sound owners ctor,global,forward,tag,noGlobal,noCtor,
    fun p mem => plain_sound (parents p mem),?_,?_⟩
  · intro m mem
    have l := methods m mem
    unfold linked at l
    split at l <;> try contradiction
    exact ⟨_,by constructor; assumption; exact entry_sound owners l⟩
  · intro a
    have pair := access a (by cases a <;> decide)
    unfold paired at pair
    split at pair <;> try contradiction
    obtain ⟨g,s⟩ := Bool.and_eq_true_iff.mp pair
    exact ⟨_,_,by constructor; assumption; exact entry_sound owners g; exact entry_sound owners s⟩

end Ecma262.Runtime.IteratorConstructors

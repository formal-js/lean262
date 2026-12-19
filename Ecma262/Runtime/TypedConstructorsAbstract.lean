module

public import Ecma262.Runtime.TypedConstructorsInstallation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open StandardObjects Buffer WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem no_global_name : Intrinsic.TypedArray.globalName = none := by decide

inductive Code
  | abstractCtor
  | method (m : TypedMethod)
  | sort (copy : Bool)
  | species
  deriving DecidableEq

def Code.builtin : Code → Builtin
  | .abstractCtor => .typedArrayCtor none
  | .method m => .typedMethod m
  | .sort copy => .sort true copy
  | .species => .species

def identify : Flavor → Option Code
  | .builtin (.typedArrayCtor none) => some .abstractCtor
  | .builtin (.typedMethod m) => some (.method m)
  | .builtin (.sort true copy) => some (.sort copy)
  | .builtin .species => some .species
  | _ => none

def memberProperty (arity : Option Nat) (fn : ObjectId) : Property :=
  if arity.isSome then Attributes.data {} (.object fn) else ⟨.accessor (some fn) none,false,true⟩

def Member (r : Realm) (h : Heap) (base : ObjectId) (k : Key) (label : JSString)
    (arity : Option Nat) (code : Code) :=
  ∃ fn, own h base k = some (memberProperty arity fn) ∧
    Entry r h fn code.builtin label (arity.getD 0) false

def getterName (name : JSString) : Units := (lit "get ").val ++ name.val

structure Abstract (r : Realm) (h : Heap) : Prop where
  ctor : Entry r h r.typedArrayConstructor (.typedArrayCtor none) (lit "TypedArray") 0 true
  absent : own h r.globalObject (key "TypedArray") = none
  hidden : ∀ k w en conf, own h r.globalObject k ≠
    some ⟨.data (.object r.typedArrayConstructor) w,en,conf⟩
  forward : own h r.typedArrayConstructor (key "prototype") =
    some (constant.data (.object r.typedArrayProto))
  backward : own h r.typedArrayProto (key "constructor") =
    some (Attributes.data {} (.object r.typedArrayConstructor))
  ordinary : ∃ c, h.objects r.typedArrayProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧
    c.buffer = none ∧ c.undefinedSlots = []
  staticMethods : ∀ row ∈ typedStaticMethods, Member r h r.typedArrayConstructor (.str row.1)
    row.1 (some row.2.1) (.method row.2.2)
  species : Member r h r.typedArrayConstructor (.sym r.speciesSymbol) (lit "get [Symbol.species]")
    none .species
  methods : ∀ row ∈ typedMethods, Member r h r.typedArrayProto (.str row.1)
    row.1 (some row.2.1) (.method row.2.2)
  sort : Member r h r.typedArrayProto (key "sort") (lit "sort") (some 1) (.sort false)
  sorted : Member r h r.typedArrayProto (key "toSorted") (lit "toSorted") (some 1) (.sort true)
  tag : Member r h r.typedArrayProto (.sym r.tagSymbol) (lit "get [Symbol.toStringTag]")
    none (.method .tag)
  getters : ∀ row ∈ typedGetters, ∃ name, name.val = getterName row.1 ∧
    Member r h r.typedArrayProto (.str row.1) name none (.method row.2)
  iterator : own h r.typedArrayProto (.sym r.iteratorSymbol) = own h r.typedArrayProto (key "values")
  string : own h r.typedArrayProto toStringKey = own h r.arrayProto toStringKey

private def entry (r : Realm) (h : Heap) (o : ObjectId) (code : Code)
    (label : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => decide (identify c.flavor = some code ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string label)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def member (r : Realm) (h : Heap) (base : ObjectId) (k : Key) (label : JSString)
    (arity : Option Nat) (code : Code) :=
  let id := match own h base k with
    | some ⟨.data (.object o) _,_,_⟩ | some ⟨.accessor (some o) _,_,_⟩ => some o
    | _ => none
  id.any fun o =>
    decide (own h base k = some (memberProperty arity o)) &&
      entry r h o code label (arity.getD 0) false

private def hidden (r : Realm) (h : Heap) :=
  (h.objects r.globalObject).any fun c =>
    c.base.order.all fun k => match c.base.own k with
    | some ⟨.data (.object id) _,_,_⟩ => decide (id ≠ r.typedArrayConstructor)
    | _ => true

def abstractVerify (r : Realm) (h : Heap) :=
  let ctor := r.typedArrayConstructor
  let proto := r.typedArrayProto
  entry r h ctor .abstractCtor (lit "TypedArray") 0 true &&
  decide (own h r.globalObject (key "TypedArray") = none ∧
    own h ctor (key "prototype") = some (constant.data (.object proto)) ∧
    own h proto (key "constructor") = some (Attributes.data {} (.object ctor)) ∧
    own h proto (.sym r.iteratorSymbol) = own h proto (key "values") ∧
    own h proto toStringKey = own h r.arrayProto toStringKey) &&
  hidden r h &&
  ((h.objects proto).any fun c =>
    match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
        c.buffer.isNone && c.undefinedSlots.isEmpty
    | _ => false) &&
  typedStaticMethods.all (fun row => member r h ctor (.str row.1) row.1 (some row.2.1)
    (.method row.2.2)) &&
  member r h ctor (.sym r.speciesSymbol) (lit "get [Symbol.species]") none .species &&
  typedMethods.all (fun row => member r h proto (.str row.1) row.1 (some row.2.1)
    (.method row.2.2)) &&
  member r h proto (key "sort") (lit "sort") (some 1) (.sort false) &&
  member r h proto (key "toSorted") (lit "toSorted") (some 1) (.sort true) &&
  member r h proto (.sym r.tagSymbol) (lit "get [Symbol.toStringTag]") none (.method .tag) &&
  typedGetters.all fun row =>
    if fits : (getterName row.1).length < 2^53 then
      member r h proto (.str row.1) ⟨getterName row.1,fits⟩ none (.method row.2)
    else false

variable {r : Realm} {h : Heap}
private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o code label arity isCtor = true) :
    Entry r h o code.builtin label arity isCtor := by
  simp only [entry,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,found,mark,callable,rest⟩ := ok
  refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
  unfold identify at mark
  split at mark <;> cases mark <;> assumption

private theorem member_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : member r h base k label n code = true) : Member r h base k label n code := by
  simp only [member,Option.any_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨o,_,prop,yes⟩ := ok
  exact ⟨o,prop,entry_sound owners yes⟩

theorem abstractSound (owners : RealmAudit.Index.AllOwned r h) (ok : abstractVerify r h = true) :
    Abstract r h := by
  simp only [abstractVerify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ctor,g,fw,bw,it,str⟩,absent⟩,⟨c,found,ordinary⟩⟩,static⟩,species⟩,methods⟩,
    sort⟩,sorted⟩,tag⟩,getters⟩ := ok
  refine ⟨entry_sound owners ctor,g,?_,fw,bw,?_,?_,member_sound owners species,?_,
    member_sound owners sort,member_sound owners sorted,member_sound owners tag,?_,it,str⟩
  · intro k w en conf bad
    simp only [hidden, Option.any_eq_true] at absent
    obtain ⟨c,live,all⟩ := absent
    simp only [own,live,Option.bind_some] at bad
    have here := List.all_eq_true.mp all k ((c.base.domain k).mpr (by rw [bad]; rfl))
    simp [bad] at here
  · split at ordinary <;> try contradiction
    simp at ordinary
    exact ⟨c,found,by assumption,ordinary.1.1.1,ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · exact fun row mem => member_sound owners (List.all_eq_true.mp static row mem)
  · exact fun row mem => member_sound owners (List.all_eq_true.mp methods row mem)
  · intro row mem
    have yes := List.all_eq_true.mp getters row mem
    split at yes <;> try contradiction
    exact ⟨_,rfl,member_sound owners yes⟩

end Ecma262.Runtime.TypedConstructors

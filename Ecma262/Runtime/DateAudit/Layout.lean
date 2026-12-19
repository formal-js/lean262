module

public import Ecma262.Runtime.DateAudit.Installation
public import Ecma262.Runtime.RealmAudit.Index.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit.Layout
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/- An installed method is specified by equality to an entire built-in cell.
   First recover extensional equality of the property maps from their finite
   domains, then check every slot except the host-bearing realm. -/
private def sameBase (a b : Ordinary) : Bool :=
  decide (a.prototype = b.prototype ∧ a.extensible = b.extensible ∧ a.order = b.order) &&
    b.order.all (fun k => decide (a.own k = b.own k))

private theorem sameBase_eq {a b : Ordinary} (ok : sameBase a b = true) : a = b := by
  simp only [sameBase,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨parent,ext,order⟩,agree⟩ := ok
  have own : a.own = b.own := by
    funext k
    by_cases mem : k ∈ b.order
    · exact agree _ mem
    have left := mt (a.domain k).mpr (show k ∉ a.order by rw [order]; exact mem)
    have right := mt (b.domain k).mpr mem
    simp at left right
    exact left.trans right.symm
  cases a
  cases b
  simp only [] at parent ext order own
  subst_vars
  rfl

private def sameCode (op : Builtin) (fl : Flavor) : Bool :=
  match op, fl with
  | .dateNow, .builtin .dateNow | .dateParse, .builtin .dateParse
  | .dateUTC, .builtin .dateUTC => true
  | .date x, .builtin (.date y) => decide (x = y)
  | .localDate x, .builtin (.localDate y) => decide (x = y)
  | .localeFormat x, .builtin (.localeFormat y) => decide (x = y)
  | _, _ => false

private theorem sameCode_eq {op : Builtin} {fl : Flavor} (ok : sameCode op fl = true) :
    fl = .builtin op := by
  unfold sameCode at ok
  split at ok <;> first | contradiction | rfl | (cases of_decide_eq_true ok; rfl)

private def clean (c : Cell) : Bool :=
  decide (c.undefinedSlots = [] ∧ c.builtinSourceText.isNone = true ∧
    c.generatorSlots.isNone = true ∧ c.promise.isNone = true ∧
    c.syncIterator.isNone = true ∧ c.helper.isNone = true ∧
    c.wrappedIterator.isNone = true ∧ c.weakMapStorage.isNone = true ∧
    c.weakSetStorage.isNone = true ∧ c.weakRefTarget.isNone = true ∧
    c.finalization.isNone = true ∧ c.disposable.isNone = true ∧
    c.asyncDisposable.isNone = true ∧ c.buffer.isNone = true ∧
    c.pendingTyped.isNone = true ∧ c.typedArray.isNone = true ∧ c.dataView.isNone = true ∧
    c.arrayIterator.isNone = true ∧ c.isRawJSON = false ∧
    c.forInIterator.isNone = true ∧ c.privateElements.isEmpty = true ∧
    c.privateMethods.isEmpty = true ∧ c.fields.isEmpty = true ∧
    c.homeObject.isNone = true ∧ c.constructorKind = .base ∧
    c.primitive.isNone = true ∧ c.mapStorage.isNone = true ∧ c.setStorage.isNone = true ∧
    c.regExp.isNone = true ∧ c.regExpIterator.isNone = true ∧
    c.parameterMap = false ∧ c.errorData = false ∧ c.dateValue.isNone = true)

private theorem clean_eq {c : Cell} (ok : clean c = true) :
    c = {
      base := c.base, flavor := c.flavor, callable := c.callable,
      constructor := c.constructor, initialName := c.initialName, realm := c.realm} := by
  cases c
  simp only [clean,decide_eq_true_eq,Option.isNone_iff_eq_none,List.isEmpty_iff] at ok
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  rfl

variable {r : Realm} {h : Heap} {o : ObjectId} {v : Value} {s : Source} {c : Cell}

private def memberCell (r : Realm) (name : JSString) (n : Nat) (op : Builtin) (c : Cell) : Bool :=
  clean c && sameCode op c.flavor &&
    decide (c.initialName = some name ∧ c.callable = true ∧ c.constructor = op.constructible) &&
    sameBase c.base (builtFunction r op r.functionProto n name name).base

private theorem memberCell_eq {name : JSString} {n : Nat} {op : Builtin}
    (owners : RealmAudit.Index.AllOwned r h) (found : h.objects o = some c)
    (test : memberCell r name n op c = true) :
    c = builtFunction r op r.functionProto n name name := by
  simp only [memberCell,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨empty,code⟩,init,callable,ctor⟩,base⟩ := test
  refine (clean_eq empty).trans ?_
  rw [sameCode_eq code,sameBase_eq base,init,ctor,owners _ _ found callable,callable]
  rfl

private def memberSource (r : Realm) (h : Heap) (o : ObjectId) (v : Value) : Source → Bool
  | .direct w => decide (v = w)
  | .function name n op =>
    match v with
    | .object f => decide (f ≠ o) && (h.objects f).any (memberCell r name n op)
    | _ => false

private theorem memberSource_made (owners : RealmAudit.Index.AllOwned r h)
    (ok : memberSource r h o v s = true) : s.Made r o h v := by
  cases s with
  | direct w => simpa only [memberSource,decide_eq_true_eq,Source.Made] using ok
  | function name n op =>
    simp only [memberSource] at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨ne,z,found,test⟩ := ok
    exact ⟨_,rfl,ne,(memberCell_eq owners found test) ▸ found⟩

private def memberRow (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (x : Row) : Bool :=
  match c.base.own (toKey r x.name) with
  | some ⟨.data value w,false,cfg⟩ =>
    decide (w = x.writable ∧ cfg = x.configurable ∧
      (x.aliasGMT = true → c.base.own (key "toGMTString") = some ⟨.data value true,false,true⟩)) &&
    memberSource r h o value x.source
  | _ => false

private theorem memberRow_holds {x : Row} (owners : RealmAudit.Index.AllOwned r h)
    (ok : memberRow r h o c x = true) : x.Holds r o h c := by
  unfold memberRow at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,rfl,alias⟩,source⟩ := ok
  exact ⟨_,memberSource_made owners source,by assumption,alias⟩

/-- On an initialized realm the browser option selects all three Annex B
Date additions. This test also compares the alias's object identity, the
symbol's descriptor, and every prototype key in installation order. -/
def verify (r : Realm) (h : Heap) : Bool :=
  ((h.objects r.dateConstructor).any fun ctor =>
    match ctor.flavor with
    | .builtin .dateCtor =>
      decide (ctor.base.prototype = some r.functionProto) &&
        (ctorRows r).all (memberRow r h r.dateConstructor ctor)
    | _ => false) &&
  ((h.objects r.dateProto).any fun p =>
    match p.flavor with
    | .ordinary =>
      let xs := rows r r.browser r.browser r.browser
      decide (p.typedArray.isNone = true ∧ p.dateValue.isNone = true ∧
        p.base.prototype = some r.objectProto ∧ p.base.extensible = true ∧
        p.base.order = keys r xs) && xs.all (memberRow r h r.dateProto p)
    | _ => false)

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h r.browser r.browser r.browser := by
  simp only [verify,Bool.and_eq_true_iff,Option.any_eq_true] at ok
  obtain ⟨⟨ctor,found,test⟩,p,proto,methods⟩ := ok
  constructor
  · split at test <;> try contradiction
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at test
    exact ⟨ctor,found,by assumption,test.1,fun x mem => memberRow_holds owners (test.2 x mem)⟩
  · split at methods <;> try contradiction
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,Option.isNone_iff_eq_none]
      at methods
    obtain ⟨⟨array,date,parent,ext,order⟩,all⟩ := methods
    exact ⟨p,proto,by assumption,array,date,parent,ext,order,
      fun x mem => memberRow_holds owners (all x mem)⟩

end Ecma262.Runtime.DateAudit.Layout

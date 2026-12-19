module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def name (mode : Bool) := if mode then lit "AsyncGeneratorFunction" else lit "GeneratorFunction"
def tag (mode : Bool) := if mode then lit "AsyncGenerator" else lit "Generator"
def iterator (r : Realm) (mode : Bool) := if mode then r.asyncIteratorProto else r.iteratorProto

def methodName : GeneratorMethod → JSString
  | .next => lit "next"
  | .returnValue => lit "return"
  | .throwValue => lit "throw"

def code (mode : Bool) : Option GeneratorMethod → Builtin
  | some op => .generatorMethod mode op
  | none => .generatorFunctionCtor mode

def title (mode : Bool) : Option GeneratorMethod → JSString
  | some op => methodName op
  | none => name mode

private def marker : Flavor → Option (Bool × Option GeneratorMethod)
  | .builtin (.generatorFunctionCtor mode) => some (mode,none)
  | .builtin (.generatorMethod mode op) => some (mode,some op)
  | _ => none

def Entry (r : Realm) (h : Heap) (mode : Bool) (op : Option GeneratorMethod) (o : ObjectId) :=
  ∃ c, h.objects o = some c ∧ c.realm = some r ∧ c.flavor = .builtin (code mode op) ∧
    c.callable = true ∧ c.constructor = op.isNone ∧ c.base.extensible = true ∧
    c.base.prototype = some (if op.isNone then r.functionConstructor else r.functionProto) ∧
    c.base.own (key "name") = some (metadata (.string (title mode op))) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt 1)))

def Plain (h : Heap) (o parent : ObjectId) :=
  ∃ c, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.callable = false ∧ c.constructor = false ∧
    c.realm = none ∧ c.homeObject = none ∧ c.typedArray = none ∧ c.generatorSlots = none ∧
    c.undefinedSlots = [] ∧ c.fields = [] ∧ c.privateMethods = [] ∧
    c.base.prototype = some parent ∧ c.base.extensible = true ∧ h.generators o = none

structure Family (r : Realm) (h : Heap) (mode : Bool) : Prop where
  function : Entry r h mode none (r.generatorFunctionConstructor mode)
  functionProto : Plain h (r.generatorFunctionProto mode) r.functionProto
  iteratorProto : Plain h (r.generatorProto mode) (iterator r mode)
  forward : own h (r.generatorFunctionConstructor mode) (key "prototype") =
    some (constant.data (.object (r.generatorFunctionProto mode)))
  backward : own h (r.generatorFunctionProto mode) (key "constructor") =
    some (readOnly.data (.object (r.generatorFunctionConstructor mode)))
  proto : own h (r.generatorFunctionProto mode) (key "prototype") =
    some (readOnly.data (.object (r.generatorProto mode)))
  ctor : own h (r.generatorProto mode) (key "constructor") =
    some (readOnly.data (.object (r.generatorFunctionProto mode)))
  functionTag : own h (r.generatorFunctionProto mode) (.sym r.tagSymbol) =
    some (readOnly.data (.string (name mode)))
  iteratorTag : own h (r.generatorProto mode) (.sym r.tagSymbol) =
    some (readOnly.data (.string (tag mode)))
  hidden : own h r.globalObject (.str (name mode)) = none
  methods : ∀ op, ∃ fn,
    own h (r.generatorProto mode) (.str (methodName op)) =
      some (Attributes.data {} (.object fn)) ∧ Entry r h mode (some op) fn ∧
    (mode = false → op = GeneratorMethod.next → fn = r.generatorNext)

def Record (r : Realm) (h : Heap) := ∀ mode, Family r h mode

private def entry (r : Realm) (h : Heap) (mode : Bool) (op : Option GeneratorMethod) (o : ObjectId) :=
  (h.objects o).any fun c => decide (marker c.flavor = some (mode,op) ∧
    c.callable = true ∧ c.constructor = op.isNone ∧ c.base.extensible = true ∧
    c.base.prototype = some (if op.isNone then r.functionConstructor else r.functionProto) ∧
    c.base.own (key "name") = some (metadata (.string (title mode op))) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt 1))))

private def plain (h : Heap) (o parent : ObjectId) :=
  (h.generators o).isNone && ((h.objects o).any fun c =>
    match c.flavor with
    | .ordinary => !c.callable && !c.constructor && c.realm.isNone && c.homeObject.isNone &&
      c.typedArray.isNone && c.generatorSlots.isNone && c.undefinedSlots.isEmpty &&
      c.fields.isEmpty && c.privateMethods.isEmpty && decide (c.base.prototype = some parent) &&
      c.base.extensible
    | _ => false)

private def method (r : Realm) (h : Heap) (mode : Bool) (op : GeneratorMethod) :=
  match own h (r.generatorProto mode) (.str (methodName op)) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    entry r h mode (some op) fn && decide (mode = false → op = GeneratorMethod.next → fn = r.generatorNext)
  | _ => false

private def family (r : Realm) (h : Heap) (mode : Bool) :=
  entry r h mode none (r.generatorFunctionConstructor mode) &&
  plain h (r.generatorFunctionProto mode) r.functionProto &&
  plain h (r.generatorProto mode) (iterator r mode) &&
  decide (own h (r.generatorFunctionConstructor mode) (key "prototype") =
       some (constant.data (.object (r.generatorFunctionProto mode))) ∧
    own h (r.generatorFunctionProto mode) (key "constructor") =
       some (readOnly.data (.object (r.generatorFunctionConstructor mode))) ∧
    own h (r.generatorFunctionProto mode) (key "prototype") =
       some (readOnly.data (.object (r.generatorProto mode))) ∧
    own h (r.generatorProto mode) (key "constructor") =
       some (readOnly.data (.object (r.generatorFunctionProto mode))) ∧
    own h (r.generatorFunctionProto mode) (.sym r.tagSymbol) =
       some (readOnly.data (.string (name mode))) ∧
    own h (r.generatorProto mode) (.sym r.tagSymbol) =
       some (readOnly.data (.string (tag mode))) ∧
    own h r.globalObject (.str (name mode)) = none) &&
  method r h mode .next && method r h mode .returnValue && method r h mode .throwValue

def verify (r : Realm) (h : Heap) := family r h false && family r h true

variable {r : Realm} {h : Heap} {mode : Bool} {o parent : ObjectId}

private theorem entry_sound {op : Option GeneratorMethod} (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h mode op o = true) : Entry r h mode op o := by
  cases found : h.objects o with
  | none => simp [entry,found] at ok
  | some c =>
    simp only [entry,found,Option.any_some,decide_eq_true_eq] at ok
    refine ⟨_,found,owners _ _ found ok.2.1,?_,ok.2⟩
    obtain ⟨mark,_⟩ := ok
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

private theorem plain_sound (ok : plain h o parent = true) : Plain h o parent := by
  cases found : h.objects o with
  | none => simp [plain,found] at ok
  | some c =>
    simp only [plain,found,Option.any_some,Bool.and_eq_true_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨empty,ok⟩ := ok
    split at ok <;> try contradiction
    simp at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨call,ctor⟩,owner⟩,home⟩,typed⟩,gen⟩,slots⟩,fields⟩,privateMethods⟩,p⟩,ext⟩ := ok
    exact ⟨_,found,by assumption,call,ctor,owner,home,typed,gen,slots,fields,privateMethods,p,ext,empty⟩

private theorem family_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : family r h mode = true) : Family r h mode := by
  simp only [family,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ctor,fp⟩,gp⟩,link,back,down,up,ft,gt,hidden⟩,next⟩,ret⟩,thrown⟩ := ok
  refine ⟨entry_sound owners ctor,plain_sound fp,plain_sound gp,link,back,down,up,ft,gt,hidden,?_⟩
  intro op
  have checked : method r h mode op = true := by cases op <;> assumption
  unfold method at checked
  split at checked <;> try contradiction
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at checked
  exact ⟨_,by assumption,entry_sound owners checked.1,checked.2⟩

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Record r h := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  intro mode
  cases mode <;> exact family_sound owners (by assumption)

end Ecma262.Runtime.GeneratorFunctions

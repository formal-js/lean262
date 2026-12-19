module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open StandardObjects (metadata own Attributes constant readOnly)
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

/-- The public entry points use distinct builtin tags even when their
algorithms share a helper (for example, toString and valueOf). -/
inductive Role where
  | ctor | staticOp (op : StringStatic) | method (op : StringMethod)
  | pattern (op : StringPatternMethod) | compare | normalize
  | lower | upper | localeLower | localeUpper | iterator | next
  | legacy (op : LegacyStringMethod)
  deriving DecidableEq

namespace Role

def all : List Role := [.ctor,.compare,.normalize,.lower,.upper,.localeLower,.localeUpper,.iterator,
  .next,.pattern .matchOne,.pattern .matchAll,.pattern .search] ++
  StringStatic.all.map staticOp ++ StringMethod.all.map method ++ LegacyStringMethod.all.map legacy

theorem listed (op : Role) : op ∈ all := by
  cases op with
  | staticOp st =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem st.listed)))
  | method m =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m.listed))
  | legacy m => exact List.mem_append_right _ (List.mem_map_of_mem m.listed)
  | pattern m => cases m <;> decide
  | _ => decide

def enabled (r : Realm) : Role → Bool
  | .legacy _ => r.browser
  | _ => true

def target (r : Realm) : Role → ObjectId
  | .ctor => r.globalObject
  | .staticOp _ => r.stringConstructor
  | .next => r.stringIteratorProto
  | _ => r.stringProto

def name : Role → JSString
  | .ctor => lit "String"
  | .staticOp op => op.name
  | .method op => op.name
  | .pattern .matchOne => lit "match"
  | .pattern .matchAll => lit "matchAll"
  | .pattern .search => lit "search"
  | .compare => lit "localeCompare"
  | .normalize => lit "normalize"
  | .lower => lit "toLowerCase"
  | .upper => lit "toUpperCase"
  | .localeLower => lit "toLocaleLowerCase"
  | .localeUpper => lit "toLocaleUpperCase"
  | .iterator => lit "[Symbol.iterator]"
  | .next => lit "next"
  | .legacy op => op.name

def slot (r : Realm) (role : Role) : Key :=
  match role with
  | .iterator => .sym r.iteratorSymbol
  | _ => .str role.name

def length : Role → Nat
  | .ctor | .pattern _ | .compare => 1
  | .staticOp op => op.arity
  | .method op => op.arity
  | .legacy op => op.arity
  | _ => 0

def code : Role → Builtin
  | .ctor => .stringCtor
  | .staticOp op => .stringStatic op
  | .method op => .stringMethod op
  | .pattern op => .stringPattern op
  | .compare => .localeCompare
  | .normalize => .normalize
  | .lower => .stringLower
  | .upper => .stringUpper
  | .localeLower => .localeLower
  | .localeUpper => .localeUpper
  | .iterator => .stringIter
  | .next => .stringNext
  | .legacy op => .legacyString op

private def marker : Flavor → Option Role
  | .builtin .stringCtor => some .ctor
  | .builtin (.stringStatic op) => some (.staticOp op)
  | .builtin (.stringMethod op) => some (.method op)
  | .builtin (.stringPattern op) => some (.pattern op)
  | .builtin .localeCompare => some .compare
  | .builtin .normalize => some .normalize
  | .builtin .stringLower => some .lower
  | .builtin .stringUpper => some .upper
  | .builtin .localeLower => some .localeLower
  | .builtin .localeUpper => some .localeUpper
  | .builtin .stringIter => some .iterator
  | .builtin .stringNext => some .next
  | .builtin (.legacyString op) => some (.legacy op)
  | _ => none

def Spec (r : Realm) (h : Heap) (role : Role) (fn : ObjectId) : Prop :=
  own h (role.target r) (role.slot r) = some (Attributes.data {} (.object fn)) ∧
  (role = .ctor → fn = r.stringConstructor) ∧
  ∃ c, h.objects fn = some c ∧ c.realm = some r ∧ c.flavor = .builtin role.code ∧
    c.callable = true ∧ c.constructor = decide (role = .ctor) ∧
    c.base.prototype = some r.functionProto ∧ c.base.extensible = true ∧
    c.initialName = some role.name ∧
    c.base.own (key "name") = some (metadata (.string role.name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt role.length)))

def check (r : Realm) (h : Heap) (role : Role) : Bool :=
  match own h (role.target r) (role.slot r) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c => decide ((role = .ctor → fn = r.stringConstructor) ∧
      marker c.flavor = some role ∧ c.callable = true ∧ c.constructor = decide (role = .ctor) ∧
      c.base.prototype = some r.functionProto ∧ c.base.extensible = true ∧
      c.initialName = some role.name ∧ c.base.own (key "name") = some (metadata (.string role.name)) ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt role.length))))
  | _ => false

theorem sound {r : Realm} {h : Heap} {role : Role}
    (owners : RealmAudit.Index.AllOwned r h) (ok : check r h role = true) :
    ∃ fn, Spec r h role fn := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i fn found
  cases live : h.objects fn with
  | none => simp [live] at ok
  | some c =>
    simp only [live,Option.any_some,decide_eq_true_eq] at ok
    refine ⟨fn,found,ok.1,c,live,owners _ _ live ok.2.2.1,?_,ok.2.2⟩
    obtain ⟨_,mark,_⟩ := ok
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

end Role

abbrev aliases (r : Realm) (h : Heap) : Prop :=
  own h r.stringProto (key "trimLeft") = own h r.stringProto (key "trimStart") ∧
  own h r.stringProto (key "trimRight") = own h r.stringProto (key "trimEnd")

structure Record (r : Realm) (h : Heap) : Prop where
  functions : ∀ op : Role, op.enabled r = true → ∃ fn, op.Spec r h fn
  forward : own h r.stringConstructor (key "prototype") =
    some (constant.data (.object r.stringProto))
  backward : own h r.stringProto (key "constructor") =
    some (Attributes.data {} (.object r.stringConstructor))
  prototype : ∃ c, h.objects r.stringProto = some c ∧ c.flavor = .string JSString.empty ∧
    c.base.prototype = some r.objectProto ∧ c.typedArray = none ∧ c.callable = false ∧
    c.constructor = false ∧ c.base.own lengthKey = some (constant.data (.number .zero))
  iterTag : own h r.stringIteratorProto (.sym r.tagSymbol) =
    some (readOnly.data (.string (lit "String Iterator")))
  legacy : r.browser = true → aliases r h

private def links (r : Realm) (h : Heap) :=
  decide (own h r.stringConstructor (key "prototype") =
    some (constant.data (.object r.stringProto)) ∧
    own h r.stringProto (key "constructor") = some (Attributes.data {} (.object r.stringConstructor)) ∧
    own h r.stringIteratorProto (.sym r.tagSymbol) =
      some (readOnly.data (.string (lit "String Iterator"))) ∧
    (r.browser = true → aliases r h))

private def proto (r : Realm) (h : Heap) :=
  (h.objects r.stringProto).any fun c =>
    match c.flavor with
    | .string s => decide (s = JSString.empty ∧ c.base.prototype = some r.objectProto ∧
        c.callable = false ∧ c.constructor = false ∧
        c.base.own lengthKey = some (constant.data (.number .zero))) && c.typedArray.isNone
    | _ => false

def verify (r : Realm) (h : Heap) :=
  links r h && proto r h && Role.all.all (fun op => !op.enabled r || op.check r h)

theorem sound {r : Realm} {h : Heap} (owners : RealmAudit.Index.AllOwned r h)
    (ok : verify r h = true) : Record r h := by
  simp only [verify,Bool.and_eq_true_iff,links,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b,tag,legacy⟩,yes⟩,all⟩ := ok
  refine ⟨?_,a,b,?_,tag,legacy⟩
  · intro op enabled
    apply Role.sound owners
    simpa only [enabled,Bool.not_true,Bool.false_or] using List.all_eq_true.mp all op op.listed
  · cases found : h.objects r.stringProto with
    | none => simp [proto,found] at yes
    | some c =>
      simp only [proto,found,Option.any_some] at yes
      split at yes <;> try contradiction
      rename_i s flavor
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Option.isNone_iff_eq_none] at yes
      obtain ⟨⟨rfl,parent,no,nc,len⟩,off⟩ := yes
      exact ⟨c,rfl,flavor,parent,off,no,nc,len⟩

end Ecma262.Runtime.StringAudit

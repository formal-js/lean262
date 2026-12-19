module

public import Ecma262.Runtime.FundamentalConstructors.Realm
public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open StandardObjects
open WeakConstructors (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

inductive Op
  | intern | keyFor | description | string | valueOf | primitive
  deriving DecidableEq

namespace Op

def target (r : Realm) : Op → ObjectId
  | .intern | .keyFor => r.symbolConstructor
  | _ => r.symbolProto

def name : Op → JSString
  | .intern => lit "for"
  | .keyFor => lit "keyFor"
  | .description => lit "get description"
  | .string => lit "toString"
  | .valueOf => lit "valueOf"
  | .primitive => lit "[Symbol.toPrimitive]"

def property (r : Realm) : Op → Key
  | .description => key "description"
  | .primitive => .sym r.options.toPrimitiveSymbol
  | op => .str op.name

def length : Op → Nat
  | .intern | .keyFor | .primitive => 1
  | _ => 0

def code : Op → Builtin
  | .intern => .symbolFor
  | .keyFor => .symbolKeyFor
  | .description => .symbolDescription
  | .string => .symbolString
  | .valueOf | .primitive => .symbolValue

def descriptor (fn : ObjectId) : Op → Property
  | .description => ⟨.accessor (some fn) none,false,true⟩
  | .primitive => readOnly.data (.object fn)
  | _ => Attributes.data {} (.object fn)

end Op

def At (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) : Prop :=
  own h (op.target r) (op.property r) = some (op.descriptor fn) ∧
  Entry r h fn op.code op.name op.length false

/-- Properties witnessed on the actual intrinsic objects. Well-known
identities are allocated by the earlier registerKeys phase. -/
structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : FundamentalConstructors.Installed r h .symbol
  prototype : ∃ c, h.objects r.symbolProto = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧ c.primitive = none
  tag : own h r.symbolProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Symbol")))
  symbols : ∀ row ∈ wellKnownSymbols r, own h r.symbolConstructor (.str row.1) =
    some (constant.data (.symbol row.2.1))
  methods : ∀ op, ∃ fn, At r h op fn

private def implementation : Flavor → Option Op
  | .builtin .symbolFor => some .intern
  | .builtin .symbolKeyFor => some .keyFor
  | .builtin .symbolDescription => some .description
  | .builtin .symbolString => some .string
  | .builtin .symbolValue => some .valueOf
  | _ => none

private def tag : Op → Op
  | .primitive => .valueOf
  | op => op

private def test (r : Realm) (h : Heap) (op : Op) :=
  let prop := own h (op.target r) (op.property r)
  let check := fun fn =>
    decide (prop = some (op.descriptor fn)) &&
    ((h.objects fn).any fun c => decide (implementation c.flavor = some (tag op) ∧
      c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
      c.base.own (key "name") = some (metadata (.string op.name)) ∧
      c.base.own lengthKey = some (metadata (.number (.ofInt op.length)))))
  match prop with
  | some ⟨.data (.object fn) _,_,_⟩ | some ⟨.accessor (some fn) _,_,_⟩ => check fn
  | _ => false

private def ops : List Op := [.intern,.keyFor,.description,.string,.valueOf,.primitive]

def verify (r : Realm) (h : Heap) :=
  FundamentalConstructors.verify r h &&
  ((h.objects r.symbolProto).any fun c =>
    match c.flavor with
    | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
        c.primitive.isNone
    | _ => false) &&
  decide (own h r.symbolProto (.sym r.tagSymbol) = some (readOnly.data (.string (lit "Symbol")))) &&
  ((wellKnownSymbols r).all fun row => decide (own h r.symbolConstructor (.str row.1) =
    some (constant.data (.symbol row.2.1)))) &&
  ops.all (test r h)

variable {r : Realm} {h : Heap}

private theorem selected {fl : Flavor} {op : Op} (found : implementation fl = some (tag op)) :
    fl = .builtin op.code := by
  have eq : fl = .builtin (tag op).code := by
    generalize tag op = x at *
    unfold implementation at found
    split at found <;> cases found <;> rfl
  cases op <;> exact eq

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨ctor,proto⟩,tagged⟩,symbols⟩,methods⟩ := ok
  refine ⟨FundamentalConstructors.sound owners ctor .symbol,?_,tagged,symbols,?_⟩
  · cases found : h.objects r.symbolProto with
    | none => simp [found] at proto
    | some c =>
      simp only [found,Option.any_some] at proto
      split at proto <;> try contradiction
      simp at proto
      exact ⟨c,rfl,by assumption,proto.1.1,proto.1.2,proto.2⟩
  · intro op
    have yes := methods op (by cases op <;> simp [ops])
    unfold test at yes
    dsimp only at yes
    split at yes <;> try contradiction
    all_goals
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at yes
      obtain ⟨desc,c,live,code,callable,rest⟩ := yes
      exact ⟨_,desc,_,live,owners _ _ live callable,selected code,callable,rest⟩

end Ecma262.Runtime.SymbolAudit

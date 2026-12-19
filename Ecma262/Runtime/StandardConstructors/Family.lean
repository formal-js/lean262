module

public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

inductive Kind where
  | number | bigint | date | string | array
  deriving DecidableEq

namespace Kind

def all : List Kind := [.number,.bigint,.date,.string,.array]

def intrinsic : Kind → Intrinsic
  | .number => .Number
  | .bigint => .BigInt
  | .date => .Date
  | .string => .String
  | .array => .Array

def name : Kind → JSString
  | .number => lit "Number"
  | .bigint => lit "BigInt"
  | .date => lit "Date"
  | .string => lit "String"
  | .array => lit "Array"

def ctor (r : Realm) : Kind → ObjectId
  | .number => r.numberConstructor
  | .bigint => r.bigintConstructor
  | .date => r.dateConstructor
  | .string => r.stringConstructor
  | .array => r.arrayConstructor

def prototype (r : Realm) : Kind → ObjectId
  | .number => r.numberProto
  | .bigint => r.bigintProto
  | .date => r.dateProto
  | .string => r.stringProto
  | .array => r.arrayProto

def code : Kind → Builtin
  | .number => .numberCtor
  | .bigint => .bigintCtor
  | .date => .dateCtor
  | .string => .stringCtor
  | .array => .arrayCtor

def arity : Kind → Nat
  | .date => 7
  | _ => 1

theorem identity (k : Kind) (r : Realm) :
    k.intrinsic.get r = k.ctor r ∧ k.intrinsic.binding r = (k.name,k.ctor r) ∧
    constructorLength k.intrinsic = k.arity ∧ constructorParent r k.intrinsic = r.functionProto ∧
    k.code.constructible = true := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem exposed (k : Kind) (access : SharedAccess) : k.intrinsic ∈ access.bindings := by
  unfold SharedAccess.bindings
  split <;> cases k <;> decide

theorem paired (k : Kind) (r : Realm) : (k.ctor r,k.prototype r) ∈ prototypePairs r := by
  unfold prototypePairs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  cases k <;> simp [ctor,prototype]

end Kind

/-- The links at CreateIntrinsics and the subsequent global binding
are statements about the same identities in two different snapshots. -/
structure Resolved (r : Realm) (intrinsics globals : Heap) (k : Kind) : Prop where
  identity : k.intrinsic.get r = k.ctor r
  global : own globals r.globalObject (.str k.name) = some (Attributes.data {} (.object (k.ctor r)))
  function : FunctionAt r intrinsics (k.ctor r) ⟨k.name,none⟩ k.arity r.functionProto true false
  prototype : pointsTo intrinsics (k.ctor r) (key "prototype") (k.prototype r)
  back : pointsTo intrinsics (k.prototype r) (key "constructor") (k.ctor r)

theorem resolve {before globals : Heap} {thisValue : ObjectId} {config : StandardObjects.Options}
    (post : InitialState r before h globals thisValue config) (k : Kind) :
    Resolved r h globals k := by
  obtain ⟨ctor,name,len,parent,_⟩ := k.identity r
  have binding := post.globalBindings.2.2.2.2.2.2.1 k.intrinsic
    (List.mem_append_left _ (List.mem_append_right _ (k.exposed config.shared)))
  have fn := post.functions.1 k.intrinsic (List.mem_append_left _ (k.exposed .concurrent))
  rw [name,ctor] at binding
  rw [name,ctor,len,parent] at fn
  obtain ⟨forward,back⟩ := post.prototypes.2.1 _ (k.paired r)
  refine ⟨ctor,binding,fn,forward,back ?_ (.inl ?_)⟩
  · intro eq
    have impossible := post.intrinsicIds.1 k.intrinsic .Iterator (ctor.trans eq)
    cases k <;> contradiction
  · intro eq
    have impossible := post.intrinsicIds.1 k.intrinsic .WeakRef (ctor.trans eq)
    cases k <;> contradiction

/-- Executable evidence specific to the final heap. Metadata alone does
not determine the algorithm implemented by a built-in function. -/
structure Installed (r : Realm) (h : Heap) (k : Kind) : Prop where
  function : ∃ c, h.objects (k.ctor r) = some c ∧ c.flavor = .builtin k.code ∧
    c.realm = some r ∧ c.callable = true ∧ c.constructor = true ∧
    c.base.prototype = some r.functionProto ∧
    c.base.own (key "prototype") = some (constant.data (.object (k.prototype r)))
  back : own h (k.prototype r) (key "constructor") = some (Attributes.data {} (.object (k.ctor r)))

private def tag : Flavor → Option Kind
  | .builtin .numberCtor => some .number
  | .builtin .bigintCtor => some .bigint
  | .builtin .dateCtor => some .date
  | .builtin .stringCtor => some .string
  | .builtin .arrayCtor => some .array
  | _ => none

def test (r : Realm) (h : Heap) : Bool :=
  Kind.all.all fun k => match h.objects (k.ctor r) with
    | none => false
    | some c => decide (tag c.flavor = some k ∧ c.callable = true ∧ c.constructor = true ∧
      c.base.prototype = some r.functionProto ∧
      c.base.own (key "prototype") = some (constant.data (.object (k.prototype r))) ∧
      own h (k.prototype r) (key "constructor") = some (Attributes.data {} (.object (k.ctor r))))

theorem installed (owner : RealmAudit.Index.AllOwned r h) (ok : test r h = true) (k : Kind) :
    Installed r h k := by
  have t := List.all_eq_true.mp ok k (by cases k <;> decide)
  split at t
  · contradiction
  rename_i c found
  obtain ⟨op,call,ctor,parent,forward,back⟩ := of_decide_eq_true t
  refine ⟨⟨c,found,?_,owner _ _ found call,call,ctor,parent,forward⟩,back⟩
  unfold tag at op
  split at op <;> first | contradiction | cases op; assumption

end Ecma262.Runtime.StandardConstructors

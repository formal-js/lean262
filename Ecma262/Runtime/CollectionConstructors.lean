module

public import Ecma262.Runtime.CollectionInstances

@[expose] public section

namespace Ecma262.Runtime.CollectionConstructors
open StandardObjects CollectionInstances

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {before h g : Heap} {opts : StandardObjects.Options}
  {thisValue : ObjectId} {δ : Dispatch} {o : ObjectId} {c : Cell}

inductive Target where
  | collection (k : CollectionInstances.Kind)
  | proxy

def Target.name : Target → JSString
  | .collection .map => lit "Map"
  | .collection .set => lit "Set"
  | .proxy => lit "Proxy"

def Target.id : Target → Intrinsic
  | .collection .map => .Map
  | .collection .set => .Set
  | .proxy => .Proxy

def Target.ctor : Target → Realm → ObjectId
  | .collection k => k.ctor
  | .proxy => Realm.proxyConstructor

def Target.code : Target → Builtin
  | .collection k => k.code
  | .proxy => .proxyCtor

def Target.arity : Target → Nat
  | .collection _ => 0
  | .proxy => 2

theorem exposed (t : Target) (a : SharedAccess) : t.id ∈ a.bindings := by
  unfold SharedAccess.bindings
  split <;> rcases t with (_|_)|_ <;> decide +kernel

structure Resolved (r : Realm) (h g : Heap) (t : Target) : Prop where
  identity : t.id.get r = t.ctor r
  global : own g r.globalObject (.str t.name) = some (Attributes.data {} (.object (t.ctor r)))
  function : FunctionAt r h (t.ctor r) ⟨t.name,none⟩ t.arity r.functionProto true false
  prototype : match t with
    | .collection k => pointsTo h (k.ctor r) (key "prototype") (k.prototype r) ∧
        pointsTo h (k.prototype r) (key "constructor") (k.ctor r)
    | .proxy => own h r.proxyConstructor (key "prototype") = none

theorem resolve (post : InitialState r before h g thisValue opts) (t : Target) :
    Resolved r h g t := by
  have fn := post.functions.1 t.id (List.mem_append_left _ (exposed t .concurrent))
  have global := post.globalBindings.2.2.2.2.2.2.1 t.id
    (List.mem_append_left _ (List.mem_append_right _ (exposed t opts.shared)))
  refine ⟨?_,?_,?_,?_⟩
  · rcases t with (_|_)|_ <;> rfl
  · rcases t with (_|_)|_ <;> exact global
  · rcases t with (_|_)|_ <;> exact fn
  cases t with
  | proxy => exact post.prototypes.1
  | collection k =>
    obtain ⟨link,back⟩ := post.prototypes.2.1 _ (pair k r)
    refine ⟨link,back ?_ (.inl ?_)⟩
    · intro eq
      cases k
      · cases post.intrinsicIds.1 .Map .Iterator eq
      · cases post.intrinsicIds.1 .Set .Iterator eq
    · intro eq
      cases k
      · cases post.intrinsicIds.1 .Map .WeakRef eq
      · cases post.intrinsicIds.1 .Set .WeakRef eq

theorem reject_call (t : Target) (r : Realm) (receiver : Value) (args : List Value)
    (options : ScriptSyntax.Options) :
    builtinCall r (t.ctor r) t.code receiver args options = Program.raise .typeError := by
  rcases t with (_|_)|_ <;> rfl

theorem construct (k : CollectionInstances.Kind) (r : Realm) (args : List Value)
    (newTarget : ObjectId) (options : ScriptSyntax.Options) :
    builtinConstruct r (k.ctor r) k.code args newTarget options =
      some (k.create r (some newTarget) (argument args 0)) := by
  cases k <;> rfl

theorem created (k : CollectionInstances.Kind) (args : List Value)
    (nt : ObjectId) (options : ScriptSyntax.Options) (final : Heap) :
    (∃ p, builtinConstruct r (k.ctor r) k.code args nt options = some p ∧
      Runs δ h p final (.ok o)) ↔
      ∃ start proto, Runs δ h (getPrototypeFromConstructor r nt k.prototype) start (.ok proto) ∧
        start.objects o = none ∧
        Runs δ (start.set o (k.cell proto []))
          (populate k r (argument args 0) o) final (.ok o) := by
  rw [construct]
  constructor
  · rintro ⟨p,hp,run⟩
    cases hp
    exact success_iff.mp run
  · exact fun ok => ⟨_,rfl,success_iff.mpr ok⟩

def proxyCell (t u : ObjectId) (target : Cell) : Cell :=
  {base := Ordinary.create none, flavor := .proxy (some (t,u)),
   callable := target.callable, constructor := target.callable && target.constructor}

theorem proxy_create {target handler : Value} {final : Heap} :
    Runs δ h (proxyCreate target handler) final (.ok o) ↔
    ∃ t u c, target = .object t ∧ handler = .object u ∧ h.objects t = some c ∧
      h.objects o = none ∧ final = h.set o (proxyCell t u c) := by
  cases target <;> cases handler <;>
    simp [proxyCreate,Program.raise,Program.fail,EnvironmentRecords.finish_iff]
  simp only [Bind.bind,Conventions.question_iff]
  constructor
  · rintro (⟨mid,c,found,ready⟩ | ⟨_,bad,_⟩)
    · obtain ⟨_,slot,rfl,eq⟩ := EnvironmentRecords.issued found
      cases eq
      exact ⟨_,slot,Instances.alloc_iff.mp ready⟩
    · obtain ⟨_,_,_,eq⟩ := EnvironmentRecords.issued bad
      contradiction
  · rintro ⟨c,found,fresh,rfl⟩
    exact .inl ⟨_,c,.step (.read found) .done,Instances.alloc_iff.mpr ⟨fresh,rfl⟩⟩

theorem proxy_construct (r : Realm) (args : List Value) (nt : ObjectId)
    (options : ScriptSyntax.Options) :
    builtinConstruct r r.proxyConstructor .proxyCtor args nt options =
      some (proxyCreate (argument args 0) (argument args 1)) := rfl

end Ecma262.Runtime.CollectionConstructors

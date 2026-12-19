module

public import Ecma262.Runtime.CollectionConstructors
public import Ecma262.Runtime.RealmAudit.Index

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionConstructors
open StandardObjects RealmAudit RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {h final : Heap} {t : Target} {initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv : Value} {nt : Option ObjectId}

def mark : Target → Flavor → Bool
  | .collection .map, .builtin .mapCtor
  | .collection .set, .builtin .setCtor
  | .proxy, .builtin .proxyCtor => true
  | _, _ => false

theorem marked {f : Flavor} (good : mark t f = true) : f = .builtin t.code := by
  unfold mark at good
  split at good <;> first | rfl | contradiction

def result (t : Target) (r : Realm) (xs : List Value) (target : ObjectId) : Program ObjectId :=
  match t with
  | .collection k => k.create r (some target) (argument xs 0)
  | .proxy => proxyCreate (argument xs 0) (argument xs 1)

theorem body (t : Target) (r : Realm) (xs : List Value) (target : ObjectId) (opt : ScriptSyntax.Options) :
    builtinConstruct r (t.ctor r) t.code xs target opt = some (result t r xs target) := by
  rcases t with (_|_)|_ <;> rfl

def verify (r : Realm) (h : Heap) :=
  [Target.collection .map,.collection .set,.proxy].all fun t =>
    (h.objects (t.ctor r)).any fun c =>
      c.callable && c.constructor && mark t c.flavor &&
      decide (c.base.prototype = some r.functionProto ∧
        own h r.globalObject (.str t.name) = some (Attributes.data {} (.object (t.ctor r)))) &&
      match t with
      | .collection k => decide (c.base.own (key "prototype") =
          some (constant.data (.object (k.prototype r))))
      | .proxy => (c.base.own (key "prototype")).isNone

structure Live (t : Target) (r : Realm) (h : Heap) : Prop where
  present : ∃ c, h.objects (t.ctor r) = some c ∧ c.realm = some r ∧
    c.flavor = .builtin t.code ∧ c.callable = true ∧ c.constructor = true ∧
    c.base.prototype = some r.functionProto ∧
    own h r.globalObject (.str t.name) = some (Attributes.data {} (.object (t.ctor r))) ∧
    c.base.own (key "prototype") = match t with
      | .collection k => some (constant.data (.object (k.prototype r)))
      | .proxy => none

theorem live (owners : Index.AllOwned r h) (pass : verify r h = true) (t : Target) : Live t r h := by
  have row := List.all_eq_true.mp pass t (by rcases t with (_|_)|_ <;> simp)
  cases found : h.objects (t.ctor r) with
  | none => simp [found] at row
  | some c =>
    simp only [found,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨⟨⟨⟨callable,ctor⟩,tag⟩,parent,global⟩,prop⟩ := row
    refine ⟨c,found,owners _ c found callable,marked tag,callable,ctor,parent,global,?_⟩
    cases t <;> simpa using prop

def boundary (t : Target) (r : Realm) (p : Program α) :=
  withContext {realm := r,function := some (t.ctor r)} (exposeThrow r p)

private theorem method {δ : Dispatch} {p : Program α} {m : Method α} {a : Outcome α}
    {o : ObjectId} {c : Cell} (found : h.objects o = some c)
    (chosen : δ.body h.contexts o c m = some p) :
    Runs δ h (invoke o m) final a ↔ Runs δ h p final a := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨_,_,seen,pick,run⟩
    cases Option.some.inj (seen.symm.trans found)
    cases Option.some.inj (pick.symm.trans chosen)
    exact run
  · exact fun run => ⟨_,_,found,chosen,run⟩

theorem Live.call {out : Outcome Value} (ok : Live t r h) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (invoke (t.ctor r) (.call recv args)) final out ↔
    Runs d h (boundary t r (.raise .typeError)) final out := by
  intro d
  obtain ⟨_,found,owner,flavor,_⟩ := ok.present
  apply method found
  simp only [d,ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some,reject_call,boundary]

theorem Live.construct {out : Outcome ObjectId} (ok : Live t r h) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (Runtime.construct (t.ctor r) args nt) final out ↔
    Runs d h (boundary t r (result t r args (nt.getD (t.ctor r)))) final out := by
  intro d
  obtain ⟨_,found,owner,flavor,_,yes,_⟩ := ok.present
  apply method found
  simp only [d,ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,yes,ite_true,
    Option.bind_some,body,Option.map_some,boundary]

end Ecma262.Runtime.CollectionConstructors

module

public import Ecma262.Runtime.InvariantAudit.InheritedHistory
public import Ecma262.Runtime.FunctionDefinitionAudit.Create

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Inherited
open Invariants Callable
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger} {k : Key} {p : Property} {d : Descriptor}
open TemplateAudit (Exact)
variable {i : ObjectId} {result : Option Property}
local notation "D" => engine r opts host sort

open FunctionPrototype
variable {op : Op} {fn : ObjectId}

/-- Real inherited method paths under any standard installation. -/
theorem installed (ins : Installed home h) (link : Link home h op fn)
    (atI : OrdinaryAt D h i c) (proto : c.base.prototype = some home.functionProto)
    (missing : c.base.own (op.key home) = none) :
    Path D h (op.key home) i (some (op.field fn)) := by
  obtain ⟨parent,live,kind,_⟩ := ins.prototype
  have field := link.1
  simp only [StandardObjects.own,live,Option.bind_some] at field
  exact .next atI missing proto (.hit (.builtin live kind) field)

theorem inherited_method (ins : Installed home h) (link : Link home h op fn)
    (atI : OrdinaryAt D h i c) (proto : c.base.prototype = some home.functionProto)
    (missing : c.base.own (op.key home) = none) (recv : Value) :
    Exact D h (invoke i (.get (op.key home) recv)) h (.object fn) ∧
    Exact D h (invoke i (.has (op.key home))) h true := by
  have path := installed ins link atI proto missing
  exact ⟨path.get True.intro recv,path.has⟩

/-- A writable prototype method delegates creation to the receiver.
The inherited @@hasInstance is nonwritable even if the receiver itself
is extensible. The receiver has no own property at the time of Set. -/
theorem shadow (ins : Installed home h) (link : Link home h op fn)
    (atI : OrdinaryAt D h i c) (proto : c.base.prototype = some home.functionProto)
    (missing : c.base.own (op.key home) = none) (v : Value) :
    let choice := if op = Op.hasInstance then (false,c.base)
      else c.base.defineOwnProperty (op.key home) (dataDescriptor v)
    Exact D h (invoke i (.set (op.key home) v (.object i))) (saved h i c choice) choice.1 := by
  obtain ⟨parent,live,kind,_⟩ := ins.prototype
  have field := link.1
  simp only [StandardObjects.own,live,Option.bind_some,Op.field] at field
  have ancestor : OrdinaryAt D h home.functionProto parent := .builtin live kind
  intro choice last out
  rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set (op.key home) v (.object i)) True.intro)]
  simp only [ordinarySet,ordinarySetWithOwnDescriptor,Bind.bind,
    ProxyAudit.exact_bind (atI.own _),missing,Option.isNone_none,↓reduceIte,
    ProxyAudit.exact_bind atI.parent,proto]
  rw [StringInstances.invoke_iff ancestor.live (p := ordinarySet _ _ _ _)
      (ancestor.methods (.set (op.key home) v (.object i)) True.intro)]
  by_cases lock : op = Op.hasInstance
  · simp only [ordinarySet,ordinarySetWithOwnDescriptor,Bind.bind,
      ProxyAudit.exact_bind (ancestor.own _),field,choice]
    rw [lock]
    exact ArrayInstances.done_iff
  simp only [ordinarySet,ordinarySetWithOwnDescriptor,Bind.bind,
    ProxyAudit.exact_bind (ancestor.own _),field,ne_eq,lock,not_false_eq_true,
    decide_true,Option.isNone_some,Bool.false_eq_true,↓reduceIte,Option.getD_some,
    ProxyAudit.exact_bind (atI.own _),missing,choice]
  exact atI.define _ _ _ _

theorem extend_installation (ext : Extends h f) (ins : Installed home h) : Installed home f := by
  obtain ⟨u,live,rest⟩ := ins.prototype
  have same (k : Key) : StandardObjects.own f home.functionProto k =
      StandardObjects.own h home.functionProto k := by
    simp [StandardObjects.own,live,ext _ _ live]
  refine ⟨⟨_,ext _ _ live,rest⟩,(same _).trans ins.constructor,?_⟩
  intro op
  obtain ⟨fn,desc,entry⟩ := ins.methods op
  obtain ⟨cell,found,more⟩ := entry.live
  exact ⟨fn,(same _).trans desc,⟨_,ext _ _ found,more⟩⟩

open FunctionDefinitionAudit

/-- The actual OrdinaryFunctionCreate operation adds a callable target
without changing the intrinsic prototype or its method objects. Only
source compilation is required beyond the operational creation input. -/
theorem created {ctx : ExecutionContext} (top : h.contexts.head? = some ctx)
    (ins : Installed ctx.realm h) (t : OrdinaryFunctionSyntax) (lexical : Bool)
    (env : EnvId) (priv : Option PrivateEnv)
    (compiled : compileFunction ctx.realm (slots h ctx t lexical env priv) opts = .ok code)
    (exec : Runs D h (ordinaryFunctionCreate ctx.realm.functionProto t.source t.params t.body
      t.strict lexical env priv t.asynchronous (some t.path) t.sourceFlags) f (.ok i)) :
    Installed ctx.realm f ∧ Targets opts (· = i) f ∧
      ∃ c, OrdinaryAt D f i c ∧ c.base.prototype = some ctx.realm.functionProto ∧
        ∀ op : Op, c.base.own (op.key ctx.realm) = none := by
  obtain ⟨fn,free,rfl,reply⟩ := (create_iff top t ctx.realm.functionProto lexical env priv).mp exec
  cases reply
  have keeps : Extends h (FunctionDefinitionAudit.created h ctx t ctx.realm.functionProto lexical env priv i) := by
    intro j u live
    have diff : j ≠ i := by rintro rfl;rw [free] at live;contradiction
    simp [FunctionDefinitionAudit.created,Heap.set,live,diff]
  let cell := functionCell h ctx t ctx.realm.functionProto lexical env priv
  have ready : Callable.Kind opts cell :=
    .function (s := slots h ctx t lexical env priv) rfl rfl ⟨_,_,rfl,compiled⟩
  have found := created_get h ctx t ctx.realm.functionProto lexical env priv i
  refine ⟨extend_installation keeps ins,?_,cell,.of_kind found ready,rfl,?_⟩
  · intro j same
    subst j
    refine ⟨_,found,ready,?_⟩
    intro k p eq
    simp only [functionCell,freshCell,Ordinary.create,Ordinary.put] at eq
    split at eq
    · cases eq;trivial
    contradiction
  intro op
  have ne : op.key ctx.realm ≠ lengthKey := by
    cases op <;> simp [Op.key,lengthKey] <;> decide
  simp [cell,functionCell,freshCell,Ordinary.create,Ordinary.put,ne]

end Ecma262.Runtime.InvariantAudit.Inherited

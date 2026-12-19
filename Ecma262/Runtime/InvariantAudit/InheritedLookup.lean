module

public import Ecma262.Runtime.InvariantAudit.InheritedStorage
public import Ecma262.Runtime.FunctionPrototype.Public

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

/-- Only the property-method dispatch of each visited node is used.
An ordinary function can therefore inherit data from a built-in,
including Function.prototype, without requiring the ancestor's own
caller, arguments or __proto__ accessors to be absent. -/
structure OrdinaryAt (δ : Dispatch) (h : Heap) (i : ObjectId) (c : Cell) : Prop where
  live : h.objects i = some c
  methods : ∀ {β} (m : Method β), Common m → δ.body h.contexts i c m = ordinaryBody i c m

theorem OrdinaryAt.of_kind (live : h.objects i = some c) (kind : Callable.Kind opts c) :
    OrdinaryAt D h i c := ⟨live,fun _ shared => kind.common shared _⟩

theorem OrdinaryAt.builtin (live : h.objects i = some c) (tag : c.flavor = .builtin code) :
    OrdinaryAt D h i c := by
  refine ⟨live,?_⟩
  intro α m common
  cases m <;> first | contradiction | simp only [engine,ecmaDispatch,runtimeDispatch,tag,builtinBody]

theorem OrdinaryAt.own (atI : OrdinaryAt δ h i c) (k : Key) :
    Exact δ h (invoke i (.own k)) h (c.base.own k) := by
  intro last out
  rw [StringInstances.invoke_iff atI.live (p := .done (c.base.own k)) (atI.methods (.own k) True.intro)]
  exact ArrayInstances.done_iff

theorem OrdinaryAt.parent (atI : OrdinaryAt δ h i c) :
    Exact δ h (invoke i .getProto) h c.base.prototype := by
  intro last out
  rw [StringInstances.invoke_iff atI.live (p := .done c.base.prototype) (atI.methods .getProto True.intro)]
  exact ArrayInstances.done_iff

/-- A path stops at the first property or a null parent. Any other
descriptors and the remainder of the chain are unconstrained. -/
inductive Path (δ : Dispatch) (h : Heap) (k : Key) : ObjectId → Option Property → Prop where
  | hit {i : ObjectId} {c : Cell} {p : Property} (atI : OrdinaryAt δ h i c) (own : c.base.own k = some p) : Path δ h k i (some p)
  | stop {i : ObjectId} {c : Cell} (atI : OrdinaryAt δ h i c) (own : c.base.own k = none)
      (parent : c.base.prototype = none) : Path δ h k i none
  | next {i : ObjectId} {c : Cell} {result : Option Property} (atI : OrdinaryAt δ h i c) (own : c.base.own k = none)
      (parent : c.base.prototype = some j) (rest : Path δ h k j result) : Path δ h k i result

theorem Path.first (path : Path δ h k i result) (found : h.objects i = some c)
    (own : c.base.own k = some p) : result = some p := by
  cases path with
  | hit atI actual | stop atI actual _ | next atI actual _ _ =>
    have eq := Option.some.inj (atI.live.symm.trans found)
    cases eq;rw [own] at actual;first | contradiction | exact actual.symm

theorem Path.has (path : Path δ h k i result) :
    Exact δ h (invoke i (.has k)) h result.isSome := by
  induction path with
  | hit atI own =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryHas _ _) (atI.methods (.has k) True.intro)]
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,
      Program.bind_assoc]
    exact ArrayInstances.done_iff
  | stop atI own parent =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryHas _ _) (atI.methods (.has k) True.intro)]
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc,
      ProxyAudit.exact_bind (atI.own k),own,Ecma262.Runtime.Program.pure_bind,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      ProxyAudit.exact_bind atI.parent,parent]
    exact ArrayInstances.done_iff
  | next atI own parent _ ih =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryHas _ _) (atI.methods (.has k) True.intro)]
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc,
      ProxyAudit.exact_bind (atI.own k),own,Ecma262.Runtime.Program.pure_bind,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      ProxyAudit.exact_bind atI.parent,parent]
    exact ih _ _

def read : Option Property → Value
  | some ⟨.data v _,_,_⟩ => v
  | _ => .undefined

def readable : Option Property → Prop
  | some ⟨.accessor (some _) _,_,_⟩ => False
  | _ => True

theorem Path.get (path : Path δ h k i result) (ok : readable result) (recv : Value) :
    Exact δ h (invoke i (.get k recv)) h (read result) := by
  induction path with
  | hit atI own =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryGet _ _ _) (atI.methods (.get k recv) True.intro)]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own]
    rename_i _ _ prop
    rcases prop with ⟨⟨_,_⟩|⟨_|_,_⟩,_,_⟩ <;> first | contradiction | exact ArrayInstances.done_iff
  | stop atI own parent =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryGet _ _ _) (atI.methods (.get k recv) True.intro)]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,ProxyAudit.exact_bind atI.parent,parent]
    exact ArrayInstances.done_iff
  | next atI own parent _ ih =>
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinaryGet _ _ _) (atI.methods (.get k recv) True.intro)]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,ProxyAudit.exact_bind atI.parent,parent]
    exact ih ok _ _

end Ecma262.Runtime.InvariantAudit.Inherited

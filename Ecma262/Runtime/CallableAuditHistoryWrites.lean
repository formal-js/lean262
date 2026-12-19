module

public import Ecma262.Runtime.CallableAuditHistoryEffects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

theorem saved_stack {pair : Bool × Ordinary} (move : Move h (Inherited.saved h i c pair)) :
    Restored h (Inherited.saved h i c pair) :=
  ⟨move,by unfold Inherited.saved;split <;> rfl⟩

theorem Safe.erase (atI : OrdinaryAt δ h i c) : Safe δ h (invoke i (.delete k)) := by
  apply Safe.exactly (t := Inherited.saved h i c (c.base.delete k)) (x := (c.base.delete k).1)
  · intro f out
    rw [StringInstances.invoke_iff atI.live (p := saveChange _ _ _)
      (atI.methods (.delete k) True.intro)]
    exact commit atI.live _ _ _
  exact saved_stack (.delete atI.live _)

theorem Safe.data (atI : OrdinaryAt δ h i c) (k : Key) (v : Value) (w e b : Option Bool) :
    Safe δ h (invoke i (.defineOwn k ⟨.data (some v) w,e,b⟩)) :=
  .exactly (atI.define k _) (saved_stack (.write atI.live k v w e b))

private theorem writable {j : ObjectId} (receiver : OrdinaryAt δ h j c) (i : ObjectId)
    (k : Key) (v : Value) :
    Safe δ h (ordinarySetWithOwnDescriptor i k v (.object j)
      (some ⟨.data .undefined true,true,true⟩)) := by
  intro f out run
  simp only [ordinarySetWithOwnDescriptor,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
    Option.getD_some,Bind.bind,ProxyAudit.exact_bind (receiver.own k)] at run
  cases hit : c.base.own k with
  | none =>
    rw [hit] at run
    exact Safe.data receiver k v (some true) (some true) (some true) _ _ run
  | some prop =>
    rw [hit] at run
    rcases prop with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩
    · exact Safe.pure false _ _ run
    · exact Safe.data receiver k v none none none _ _ run
    exact Safe.pure false _ _ run

/-- The value can shadow an inherited property or overwrite an own data
property. Neither can install a new getter or setter. -/
theorem write {j : ObjectId} {result : Option Property}
    (path : Path δ h k i result) (clear : writableHere result)
    (receiver : OrdinaryAt δ h j c) (v : Value) :
    Safe δ h (invoke i (.set k v (.object j))) := by
  induction path with
  | @hit i u prop atI own =>
    intro f out run
    rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set k v (.object j)) True.intro)] at run
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own] at run
    rcases prop with ⟨⟨_,_|_⟩|⟨_,_|_⟩,_,_⟩
    · exact Safe.pure false _ _ run
    · exact writable receiver i k v _ _ run
    · exact Safe.pure false _ _ run
    contradiction
  | @stop i u atI own parent =>
    intro f out run
    rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set k v (.object j)) True.intro)] at run
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,
      ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind atI.parent,parent] at run
    exact writable receiver i k v _ _ run
  | next atI own parent _ ih =>
    intro f out run
    rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set k v (.object j)) True.intro)] at run
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,
      ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind atI.parent,parent] at run
    exact ih clear _ _ run

end Ecma262.Runtime.CallableAudit.Nested

module

public import Ecma262.Runtime.InvariantAudit.InheritedSet
public import Ecma262.Runtime.ObjectInheritance.Ordinary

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

/-- Paths are required only for operations performing property lookup.
There is no path premise for own-property and prototype operations.
For Get and Set, callbacks other than undefined accessors are separate
from the data path, and this result makes no assumption about their code. -/
def Lookup {β : Type} (δ : Dispatch) (h : Heap) (i : ObjectId) : Method β → Prop
  | .has k => ∃ result, Path δ h k i result
  | .get k _ => ∃ result, Path δ h k i result ∧ readable result
  | .set k _ recv => ReceiverOK δ h recv ∧ ∃ result, Path δ h k i result ∧ writableHere result
  | _ => True

theorem property_result (atI : OrdinaryAt D h i c) (shared : Common m) (ess : essential m = true)
    (typed : wellTyped h m) (lookup : Lookup D h i m)
    (exec : Runs D h (invoke i m) f out) :
    Change h f ∧ ∃ x, out = .ok x ∧ Answer h f i c m x := by
  cases m with
  | call | construct | isArray | protoCycle => contradiction
  | own k =>
    obtain ⟨rfl,rfl⟩ := (atI.own k _ _).mp exec
    exact ⟨.refl _,_,rfl,rfl,rfl⟩
  | getProto =>
    obtain ⟨rfl,rfl⟩ := (atI.parent _ _).mp exec
    exact ⟨.refl _,_,rfl,rfl,rfl⟩
  | setProto p =>
    rw [StringInstances.invoke_iff atI.live (p := ordinarySetPrototypeOf i c p)
      (atI.methods (.setProto p) True.intro)] at exec
    obtain ⟨_,choice,rfl⟩ := (ObjectInheritance.ordinary atI.live).mp exec
    cases choice with
    | unchanged same => exact ⟨.refl _,_,rfl,fun _ _ => same⟩
    | locked | cycle => exact ⟨.refl _,_,rfl,by simp [Answer]⟩
    | accept _ open_ _ =>
      exact ⟨.update atI.live (preserves_proto _ _ (.inl open_)) id,_,rfl,by simp [Answer,open_]⟩
  | extensible =>
    rw [StringInstances.invoke_iff atI.live (p := .done c.base.extensible)
      (atI.methods .extensible True.intro)] at exec
    cases exec;exact ⟨.refl _,_,rfl,rfl,rfl⟩
  | prevent =>
    rw [StringInstances.invoke_iff atI.live (p := saveChange i c (true,c.base.preventExtensions))
      (atI.methods .prevent True.intro)] at exec
    obtain ⟨rfl,rfl⟩ := (commit atI.live _ _ _).mp exec
    exact ⟨.update atI.live (preserves_prevent _) id,true,rfl,rfl,
      {c with base := c.base.preventExtensions},by simp [Heap.set,saved],rfl⟩
  | defineOwn k d =>
    obtain ⟨rfl,rfl⟩ := (atI.define k d _ _).mp exec
    exact ⟨saved_change (.define atI.live k typed),_,rfl,rfl⟩
  | delete k =>
    rw [StringInstances.invoke_iff atI.live (p := saveChange i c (c.base.delete k))
      (atI.methods (.delete k) True.intro)] at exec
    obtain ⟨rfl,rfl⟩ := (commit atI.live _ _ _).mp exec
    exact ⟨saved_change (.delete atI.live k),_,rfl,rfl⟩
  | ownKeys =>
    rw [StringInstances.invoke_iff atI.live (p := .done c.base.ownPropertyKeys)
      (atI.methods .ownKeys True.intro)] at exec
    cases exec;exact ⟨.refl _,_,rfl,rfl,rfl⟩
  | has k =>
    obtain ⟨result,path⟩ := lookup
    obtain ⟨rfl,rfl⟩ := (path.has _ _).mp exec
    refine ⟨.refl _,_,rfl,?_⟩
    intro p own
    rw [path.first atI.live own];rfl
  | get k recv =>
    obtain ⟨result,path,ok⟩ := lookup
    obtain ⟨rfl,rfl⟩ := (path.get ok recv _ _).mp exec
    refine ⟨.refl _,_,rfl,?_⟩
    intro p own
    rw [path.first atI.live own]
    rcases p with ⟨⟨_,_⟩|⟨_,_⟩,_,_⟩ <;> rfl
  | set k v recv =>
    obtain ⟨receiver,result,path,ok⟩ := lookup
    obtain ⟨_,_,work,change,allowed⟩ := path.set ok v recv receiver
    obtain ⟨rfl,rfl⟩ := (work _ _).mp exec
    refine ⟨change,_,rfl,?_⟩
    intro p own
    rw [path.first atI.live own] at allowed
    rcases p with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;> exact allowed

theorem exposed (atI : OrdinaryAt D h i c) (shared : Common m) (ess : essential m = true)
    (typed : wellTyped h m) (lookup : Lookup D h i m)
    (exec : Runs D h (exposeThrow home (invoke i m)) f out) :
    Change h f ∧ ∃ x, out = .ok x ∧ Answer h f i c m x := by
  change ReferenceRecords.run D (Program.bind (Program.capture (invoke i m)) _) h f out at exec
  rw [ArgumentAudit.run_inspect] at exec
  obtain ⟨_,_,body,finish⟩ := exec
  obtain ⟨change,x,rfl,ans⟩ := property_result atI shared ess typed lookup body
  cases finish
  exact ⟨change,x,rfl,ans⟩

theorem normal_result (full : Full h c.base) (ans : Answer h f i c m x) :
    normalResult f m x := by
  cases m <;> try trivial
  case own k =>
    cases x with
    | none => trivial
    | some p => obtain ⟨rfl,eq⟩ := ans;exact full _ _ eq.symm

end Ecma262.Runtime.InvariantAudit.Inherited

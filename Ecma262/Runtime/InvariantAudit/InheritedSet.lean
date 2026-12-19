module

public import Ecma262.Runtime.InvariantAudit.InheritedLookup

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Inherited
open Invariants Callable
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger} {k : Key} {p : Property} {d : Descriptor}
open TemplateAudit (Exact)
open ReferenceRecords
variable {i : ObjectId} {result : Option Property}
local notation "D" => engine r opts host sort

def saved (h : Heap) (i : ObjectId) (c : Cell) (value : Bool × Ordinary) :=
  if value.1 then h.set i {c with base := value.2} else h

theorem commit (live : h.objects i = some c) (value : Bool × Ordinary) :
    Exact δ h (saveChange i c value) (saved h i c value) value.1 := by
  rcases value with ⟨_|_,base⟩
  · exact .done _ _ _
  intro last out
  change run δ (Program.bind (write i {c with base}) (fun _ => .done true)) h last out ↔ _
  rw [run_bind,run_write]
  simp only [run_done,followed,success,ReferenceRecords.writeSlot,saved,↓reduceIte]
  grind

theorem saved_change {v : Bool × Ordinary} (ok : Change h (h.set i {c with base := v.2})) :
    Change h (saved h i c v) := by
  unfold saved; split
  · exact ok
  exact .refl _

theorem OrdinaryAt.define (atI : OrdinaryAt δ h i c) (k : Key) (d : Descriptor) :
    Exact δ h (invoke i (.defineOwn k d))
      (saved h i c (c.base.defineOwnProperty k d)) (c.base.defineOwnProperty k d).1 := by
  intro last out
  rw [StringInstances.invoke_iff atI.live (p := saveChange _ _ _)
    (atI.methods (.defineOwn k d) True.intro)]
  exact commit atI.live _ _ _

def ReceiverOK (δ : Dispatch) (h : Heap) : Value → Prop
  | .object obj => ∃ t, OrdinaryAt δ h obj t
  | _ => True

def Writes (δ : Dispatch) (h : Heap) (p : Program Bool) :=
  ∃ f b, Exact δ h p f b ∧ Change h f

theorem Writes.no : Writes δ h (.done false) := ⟨_,_,.done _ _ _,.refl _⟩

theorem Writes.after {p : Program α} {k : α → Program Bool}
    (head : Exact δ h p h x) (more : Writes δ h (k x)) : Writes δ h (p.bind k) := by
  obtain ⟨_,_,exactly,change⟩ := more
  exact ⟨_,_,head.bind exactly,change⟩

theorem Writes.define (atI : OrdinaryAt δ h i c) (k : Key) (ok : descriptorInput h d) :
    Writes δ h (invoke i (.defineOwn k d)) :=
  ⟨_,_,atI.define k d,saved_change (.define atI.live k ok)⟩

/-- The target need not be the receiver. A writable inherited property
can create a shadowing own property or update an existing data
property, and an accessor on the receiver blocks both branches. -/
theorem write_data (i : ObjectId) (k : Key) (v recv : Value) (ok : ReceiverOK δ h recv) :
    Writes δ h (ordinarySetWithOwnDescriptor i k v recv
      (some ⟨.data .undefined true,true,true⟩)) := by
  cases recv <;> try exact .no
  obtain ⟨u,receiver⟩ := ok
  apply Writes.after (receiver.own k)
  cases u.base.own k with
  | none => exact .define receiver k (d := dataDescriptor v) True.intro
  | some p =>
    rcases p with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;> try exact .no
    exact .define receiver k (d := {fields := .data (some v) none}) True.intro

def writableHere : Option Property → Prop
  | some ⟨.accessor _ (some _),_,_⟩ => False
  | _ => True

def allowedResult (b : Bool) : Option Property → Prop
  | some ⟨.data _ true,_,_⟩ | none => True
  | _ => b = false

theorem Path.set (path : Path δ h k i result) (clear : writableHere result)
    (v recv : Value) (ok : ReceiverOK δ h recv) :
    ∃ f b, Exact δ h (invoke i (.set k v recv)) f b ∧ Change h f ∧ allowedResult b result := by
  induction path with
  | @hit i c p atI own =>
    have reduce {f b} (work : Exact δ h (ordinarySetWithOwnDescriptor i k v recv (some p)) f b) :
        Exact δ h (invoke i (.set k v recv)) f b := by
      intro last out
      rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
        (atI.methods (.set k v recv) True.intro)]
      simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own]
      exact work last out
    rcases p with ⟨⟨_,_|_⟩|⟨_,_|_⟩,_,_⟩ <;>
      first | contradiction | exact ⟨_,_,reduce (.done _ _ false),.refl _,rfl⟩ | skip
    obtain ⟨_,_,work,change⟩ := write_data i k v recv ok
    exact ⟨_,_,reduce work,change,True.intro⟩
  | @stop i c atI own parent =>
    obtain ⟨_,yes,work,change⟩ := write_data i k v recv ok
    refine ⟨_,yes,?_,change,True.intro⟩
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set k v recv) True.intro)]
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,
      ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind atI.parent,parent]
    exact work last out
  | next atI own parent _ ih =>
    obtain ⟨_,_,work,change,allowed⟩ := ih clear
    refine ⟨_,_,?_,change,allowed⟩
    intro last out
    rw [StringInstances.invoke_iff atI.live (p := ordinarySet _ _ _ _)
      (atI.methods (.set k v recv) True.intro)]
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (atI.own k),own,
      ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind atI.parent,parent]
    exact work last out

end Ecma262.Runtime.InvariantAudit.Inherited

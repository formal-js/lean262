module

public import Ecma262.Runtime.ObjectLegacy.Define

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLegacy
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def answer (getter : Bool) : Property → Value
  | ⟨.accessor g s,_,_⟩ => accessorValue (if getter then g else s)
  | ⟨.data ..,_,_⟩ => .undefined

/-- The first actual descriptor ends lookup, even for a data property
or an undefined accessor. Only a missing descriptor permits GetPrototypeOf.
Proxy traps may change the heap on every edge, including revisits. -/
inductive Walk (δ : Dispatch) (getter : Bool) (k : Key) :
    Heap → ObjectId → Heap → Outcome Value → Prop where
  | found (own : method δ o (.own k) h z (.ok (some p))) :
      Walk δ getter k h o z (.ok (answer getter p))
  | endOfChain (absent : method δ o (.own k) h m (.ok none))
      (last : method δ o .getProto m z (.ok none)) :
      Walk δ getter k h o z (.ok .undefined)
  | ownError (bad : method δ o (.own k) h z (.error e)) :
      Walk δ getter k h o z (.error e)
  | prototypeError (absent : method δ o (.own k) h m (.ok none))
      (bad : method δ o .getProto m z (.error e)) :
      Walk δ getter k h o z (.error e)
  | next (absent : method δ o (.own k) h m (.ok none))
      (parent : method δ o .getProto m t (.ok (some p)))
      (tail : Walk δ getter k t p z out) : Walk δ getter k h o z out

variable {δ : Dispatch} {r : Realm} {getter : Bool} {h z : Heap}
  {v name : Value} {o : ObjectId} {k : Key} {e : Abrupt} {out : Outcome Value}

private def probe (getter : Bool) (k : Key) (o : ObjectId) : Program (ObjectId ⊕ Value) := do
  match ← invoke o (.own k) with
  | some ⟨.accessor g s,_,_⟩ => return .inr (accessorValue (if getter then g else s))
  | some _ => return .inr .undefined
  | none =>
    match ← invoke o .getProto with
    | none => return .inr .undefined
    | some p => return .inl p

private theorem probe_eq :
    run δ (probe getter k o) =
      followed (method δ o (.own k)) fun current =>
        match current with
        | some p => success (.inr (answer getter p))
        | none => followed (method δ o .getProto) fun proto =>
            success (match proto with | none => .inr .undefined | some p => .inl p) := by
  simp only [probe,Bind.bind,pure,run_bind,run_invoke]
  congr 1
  funext current
  rcases current with _|⟨f,en,cfg⟩
  · rw [run_bind,run_invoke]
    congr 1
    funext parent
    cases parent <;> exact run_done _
  · cases f <;> exact run_done _

theorem walk_iff :
    Runs δ h (Program.repeatFrom o (probe getter k)) z out ↔ Walk δ getter k h o z out := by
  rw [Conventions.repeat_iff]
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun h o z out => Walk δ getter k h o z out) ?_ ?_ ?_ steps
    · intro start last obj value term
      change run δ _ _ _ _ at term
      rw [probe_eq,followed_ok] at term
      obtain ⟨m,(_|p),read,rest⟩ := term
      · obtain ⟨_,(_|q),proto,rfl,eq⟩ := followed_ok.mp rest
        · cases eq; exact .endOfChain read proto
        · cases eq
      · obtain ⟨rfl,eq⟩ := rest; cases eq; exact .found read
    · intro start last obj err term
      change run δ _ _ _ _ at term
      rw [probe_eq,followed_error] at term
      rcases term with bad|⟨m,(_|p),read,rest⟩
      · exact .ownError bad
      · rcases followed_error.mp rest with bad|⟨_,_,_,_,eq⟩
        · exact .prototypeError read bad
        · cases eq
      · cases rest.2
    · intro start mid last obj parent result step tail
      change run δ _ _ _ _ at step
      rw [probe_eq,followed_ok] at step
      obtain ⟨m,(_|p),read,rest⟩ := step
      · obtain ⟨_,(_|q),proto,rfl,eq⟩ := followed_ok.mp rest
        · cases eq
        · cases eq; exact .next read proto tail
      · cases rest.2
  · intro trace
    induction trace with
    | found own =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [probe_eq]
      exact .inl ⟨_,_,own,rfl,rfl⟩
    | endOfChain absent last =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [probe_eq]
      exact .inl ⟨_,_,absent,.inl ⟨_,_,last,rfl,rfl⟩⟩
    | ownError bad =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [probe_eq]
      exact .inr ⟨_,bad,rfl⟩
    | prototypeError absent bad =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [probe_eq]
      exact .inl ⟨_,_,absent,.inr ⟨_,bad,rfl⟩⟩
    | next absent parent tail ih =>
      refine .more ?_ ih
      change run δ _ _ _ _
      rw [probe_eq]
      exact .inl ⟨_,_,absent,.inl ⟨_,_,parent,rfl,rfl⟩⟩

def lookup (δ : Dispatch) (r : Realm) (getter : Bool) (v name : Value) : Effect Value :=
  followed (objectFor r v) fun obj =>
  followed (convert δ r name) fun k =>
    fun h z out => Walk δ getter k h obj z out

theorem run_lookup :
    run δ (ObjectProto.legacyLookup r getter v name) = lookup δ r getter v name := by
  change run δ (Program.bind (toObject r v) (fun o => Program.bind (propertyKey r name)
    (fun k => Program.repeatFrom o (probe getter k)))) = _
  simp only [run_bind,run_object,ReflectAudit.key_step,lookup]
  congr 1; funext obj
  congr 1; funext key
  funext start last result
  exact propext walk_iff

theorem lookup_ok :
    lookup δ r getter v name h z (.ok value) ↔
      ∃ m obj t key, objectFor r v h m (.ok obj) ∧ convert δ r name m t (.ok key) ∧
        Walk δ getter key t obj z (.ok value) := by
  simp only [lookup,followed_ok]
  constructor
  · rintro ⟨_,_,obj,_,_,key,trace⟩; exact ⟨_,_,_,_,obj,key,trace⟩
  · rintro ⟨_,_,_,_,obj,key,trace⟩; exact ⟨_,_,obj,_,_,key,trace⟩

theorem lookup_error :
    lookup δ r getter v name h z (.error e) ↔
      objectFor r v h z (.error e) ∨ ∃ m obj, objectFor r v h m (.ok obj) ∧
        (convert δ r name m z (.error e) ∨
         ∃ t key, convert δ r name m t (.ok key) ∧ Walk δ getter key t obj z (.error e)) := by
  simp only [lookup,followed_error]

end Ecma262.Runtime.ObjectLegacy

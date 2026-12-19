module

public import Ecma262.Runtime.RegExpResultsAudit.Recipe

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The array, its optional groups dictionary and all original objects
live at disjoint addresses. All definitions act only on the fresh
objects, even when the same group name is written more than once. -/
structure State (root : Heap) (arr : ObjectId) (groups : Option ObjectId) (n : Nat) (h : Heap) : Prop where
  frame : Keeps root h
  fresh : root.objects arr = none
  ready : ∃ c, h.objects arr = some c ∧ Ready c n
  group : ∀ {g}, groups = some g → root.objects g = none ∧ arr ≠ g ∧
    ∃ c, h.objects g = some c ∧ Dict c

def Maintained (root : Heap) (arr : ObjectId) (groups : Option ObjectId) (n : Nat) (h : Heap) (_ : Unit) :=
  State root arr groups n h

theorem State.later (st : State root arr groups n h) (more : Keeps h f) :
    State root arr groups n f := by
  obtain ⟨c,live,ok⟩ := st.ready
  refine ⟨Keeps.trans st.frame more,st.fresh,⟨_,more live,ok⟩,?_⟩
  intro g eq
  obtain ⟨free,sep,_,found,dict⟩ := st.group eq
  exact ⟨free,sep,_,more found,dict⟩

theorem start (small : n < 2^32) (r : Realm) (δ : Dispatch) (h : Heap) :
    Sim δ h (arrayCreate r n) (fresh (ArrayInstances.initial r n))
      (fun m a => State h a none n m) := by
  constructor
  · intro f out
    rw [ArrayInstances.create_iff,ite_eq_left small]
    simp only [RegExpResultsAudit.fresh,and_assoc]
  · rintro _ id ⟨free,rfl⟩
    obtain ⟨valid,_,ext,_,len,absent⟩ := ArrayInstances.initial_properties r none small
    refine ⟨Keeps.refl.update free _,free,⟨_,Heap.get_set ..,valid,
      ArrayInstances.shape_at valid ⟨small,len⟩,ext,?_⟩,by intros;contradiction⟩
    intro k p ne present
    rw [absent k ne] at present
    contradiction
  · intro space
    obtain ⟨_,_,free⟩ := space.next 0
    exact ⟨_,_,⟨free,rfl⟩,space.write _ _⟩

theorem State.bound (st : State root arr groups n h) : n < 2^32 :=
  let ⟨_,_,ok⟩ := st.ready
  ok.shape.bound

theorem State.add (st : State root arr groups n h) (arrays : Arrays δ)
    (ne : k ≠ lengthKey) (lt : ∀ i, Ordinary.arrayIndex k = some i → i < n) (v : Value) :
    Sim δ h (createDataPropertyOrThrow arr k v) (store arr k v) (Maintained root arr groups n) := by
  obtain ⟨c,live,ok⟩ := st.ready
  have shape := TemplateAudit.shape_put ok.shape ne lt (data v)
  apply Sim.store live
  · cases e : Ordinary.arrayIndex k with
    | none => exact TemplateAudit.nonindex arrays live ok.valid ne e (ok.allows ne v)
    | some i => exact TemplateAudit.below arrays live ok.valid ok.shape e (lt _ e) (ok.allows ne v)
  refine ⟨Keeps.update st.frame st.fresh _,st.fresh,⟨_,Heap.get_set ..,
    ArrayInstances.replace ok.valid shape,shape,ok.extensible,?_⟩,?_⟩
  · intro l p diff own
    by_cases e : l = k
    · subst l; exact ⟨v,by simpa [put,Ordinary.put,eq_comm] using own⟩
    · exact ok.defaultData l p diff (by simpa [put,Ordinary.put,e] using own)
  · intro g eq
    obtain ⟨free,sep,_,found,dict⟩ := st.group eq
    exact ⟨free,sep,_,(Heap.get_other _ _ _ _ sep.symm).trans found,dict⟩

theorem State.attribute (st : State root arr groups n h) (arrays : Arrays δ)
    (ne : k ≠ lengthKey) (non : Ordinary.arrayIndex k = none) (v : Value) :
    Sim δ h (createDataPropertyOrThrow arr k v) (store arr k v) (Maintained root arr groups n) :=
  st.add arrays ne (by simp [non]) v

def atIndex (arr : ObjectId) (i : Nat) (v : Value) :=
  thenDo (decimalKey i) fun k => store arr k v

theorem State.index (st : State root arr groups n h) (arrays : Arrays δ) (lt : i < n) (v : Value) :
    Sim δ h (do createDataPropertyOrThrow arr (← indexKey i) v) (atIndex arr i v)
      (Maintained root arr groups n) := by
  refine (Sim.decimal δ h (by have := st.bound;omega : i < 2^32-1)).bind ?_
  rintro _ k ⟨rfl,idx⟩
  exact st.add arrays (ArrayInstances.not_length idx)
    (by intro j e;cases idx.symm.trans e;exact lt) v

def named (groups : Option ObjectId) (s : JSString) (v : Value) : Recipe Unit :=
  match groups with
  | none => fun _ _ _ => False
  | some o => store o (.str s) v

theorem State.name (st : State root arr groups n h) (ordinary : OrdinaryMethods δ)
    (present : groups.isSome = true) (s : JSString) (v : Value) :
    Sim δ h (putGroup groups s v) (named groups s v)
      (Maintained root arr groups n) := by
  cases groups with
  | none => contradiction
  | some g =>
    obtain ⟨free,sep,_,found,dict⟩ := st.group rfl
    apply Sim.store found (dict.exact ordinary found)
    obtain ⟨_,live,ok⟩ := st.ready
    refine ⟨Keeps.update st.frame free _,st.fresh,
      ⟨_,(Heap.get_other _ _ _ _ sep).trans live,ok⟩,?_⟩
    rintro _ eq
    cases eq
    exact ⟨free,sep,_,Heap.get_set ..,dict.write⟩

def dictionaries (has : Bool) : Recipe (Option ObjectId) :=
  if has then thenDo (RegExpResultsAudit.fresh blank) fun g => immediate (some g) else immediate none

def attach (arr : ObjectId) (has : Bool) : Recipe (Option ObjectId) :=
  thenDo (dictionaries has) fun g =>
    thenDo (store arr (key "groups") ((g.map Value.object).getD .undefined)) fun _ => immediate g

private theorem State.dict (st : State root arr none n h) (δ : Dispatch) :
    Sim δ h (ordinaryObjectCreate none) (RegExpResultsAudit.fresh blank) (fun m g => State root arr (some g) n m) := by
  constructor
  · intro f out
    change Runs δ h (alloc blank) _ _ ↔ _
    rw [ArrayInstances.alloc_iff]
    simp only [RegExpResultsAudit.fresh,and_assoc]
  · rintro _ g ⟨free,rfl⟩
    obtain ⟨_,live,ok⟩ := st.ready
    have sep : arr ≠ g := by intro e;rw [e,free] at live;contradiction
    have old : root.objects g = none := by
      cases eq : root.objects g with
      | none => rfl
      | some _ => have := st.frame eq; rw [free] at this;contradiction
    refine ⟨Keeps.update st.frame old _,st.fresh,⟨_,(Heap.get_other _ _ _ _ sep).trans live,ok⟩,?_⟩
    intro z eq
    cases eq
    exact ⟨old,sep,_,Heap.get_set ..,Dict.new⟩
  · intro space
    obtain ⟨_,_,free⟩ := space.next 0
    exact ⟨_,_,⟨free,rfl⟩,space.write _ _⟩

theorem State.attach (st : State root arr none n h) (arrays : Arrays δ) (has : Bool) :
    Sim δ h (makeGroups arr has) (RegExpResultsAudit.attach arr has)
      (fun m g => State root arr g n m ∧ g.isSome = has) := by
  unfold makeGroups RegExpResultsAudit.attach
  have one {m : Heap} {g : Option ObjectId} (state : State root arr g n m) :=
    state.attribute arrays (k := key "groups") (by decide) (by decide +kernel)
      ((g.map Value.object).getD .undefined)
  cases has <;> simp only [dictionaries, Bool.false_eq_true,↓reduceIte,Bind.bind]
  · apply Sim.bind (Q := fun m g => m = h ∧ g = none)
    · exact Sim.done ⟨rfl,rfl⟩
    · rintro _ _ ⟨rfl,rfl⟩
      exact (one st).bind fun _ _ more => Sim.done ⟨more,rfl⟩
  · rw [assoc]
    refine (st.dict δ).bind ?_
    intro m g more
    apply Sim.bind (Q := fun z a => z = m ∧ a = some g)
    · exact Sim.done ⟨rfl,rfl⟩
    · rintro _ _ ⟨rfl,rfl⟩
      exact (one more).bind fun _ _ last => Sim.done ⟨last,rfl⟩

end Ecma262.Runtime.RegExpResultsAudit

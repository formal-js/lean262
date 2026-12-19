module

public import Ecma262.Runtime.TypedJoin.Shared
public import Ecma262.Runtime.TypedIndex.Has

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

open TypedIndex (getElement)
open ArrayJoin (visit readAt Trace field)
variable {s : JSString} {methodName : Option Key} {time : Nat}
    {parts : List JSString} {err : Option Abrupt}

theorem typed_get (text : s.val = digits decimal i) (safe : i < 2^53) :
    run δ (typedGet r o (.str s) recv) = getElement δ o (.ofInt i) := by
  simp only [typedGet,Bind.bind,run_bind,TypedIndex.key text safe,followed_success,TypedIndex.run_get]

theorem numeric (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some v) (text : s.val = digits decimal i) (safe : i < 2^53) :
    method dispatch o (.get (.str s) recv) h z out ↔
      getElement dispatch o (.ofInt i) h z out := by
  let caller := (h.contexts.head?.map ExecutionContext.realm).getD base
  have body : (dispatch).body h.contexts o c (.get (.str s) recv) =
      some (typedGet caller o (.str s) recv) := by
    simp [ecmaDispatch,runtimeDispatch,plain,typed,typedArrayBody,caller]
  rw [← typed_get (r := caller) (recv := recv) text safe,← run_invoke]
  exact StringInstances.invoke_iff found body

/-- The Get in JoinIndexedProperties goes through the integer-indexed
internal method, including when a previous callback has shrunk the view. -/
theorem indexed (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some v) (safe : i < 2^53) :
    readAt dispatch o i h z out ↔ getElement dispatch o (.ofInt i) h z out := by
  constructor
  · rintro ⟨_,render,access⟩
    exact (numeric found plain typed (Index.ofInt_digits i safe render) safe).mp access
  · intro access
    obtain ⟨s,render⟩ := Number.ToString.total (.ofInt i) decimal
    exact ⟨s,render,(numeric found plain typed (Index.ofInt_digits i safe render) safe).mpr access⟩

theorem element (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some v) (safe : i < 2^53) :
    visit dispatch r o methodName args i h z out ↔
      followed (getElement dispatch o (.ofInt i)) (field dispatch r methodName args) h z out := by
  simp only [visit,followed,indexed found plain typed safe]

/-- This demand on the heap is local to one index. It applies to a
detached view, an out-of-bounds fixed view, or just the missing suffix
of a tracking view, as proved below. -/
def Lost (δ : Dispatch) (h : Heap) (o : ObjectId) (i : Nat) :=
  ∀ z out, TypedIndex.valid δ o (.ofInt i) h z out ↔ z = h ∧ out = .ok false

theorem empty (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some v) (safe : i < 2^53) (bad : Lost dispatch h o i) :
    visit dispatch r o methodName args i h z out ↔ z = h ∧ out = .ok JSString.empty := by
  rw [element found plain typed safe,getElement,OperatorsAudit.followed_assoc]
  unfold Lost at bad
  rw [followed]
  constructor
  · rintro (⟨_,_,test,rest⟩ | ⟨_,test,_⟩)
    · obtain ⟨rfl,eq⟩ := (bad _ _).mp test
      cases eq
      change followed (success Value.undefined) _ _ _ _ at rest
      rw [followed_success] at rest
      exact rest
    · cases ((bad _ _).mp test).2
  · intro done
    refine .inl ⟨h,false,(bad _ _).mpr ⟨rfl,rfl⟩,?_⟩
    change followed (success Value.undefined) _ _ _ _
    rw [followed_success]
    exact done

/-- Once all remaining indices have become invalid, no more user code
runs. The trace still contains all remaining empty fields. -/
theorem empty_suffix (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some v) (safe : i+n ≤ 2^53)
    (lost : ∀ j, i ≤ j → j < i+n → Lost dispatch h o j) :
    Trace (visit dispatch r o methodName args) i n h z parts err ↔
      z = h ∧ parts = List.replicate n JSString.empty ∧ err = none := by
  induction n generalizing i parts with
  | zero =>
    constructor
    · intro trace; cases trace; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact .done
  | succ n ih =>
    have next (xs : List JSString) := ih (parts := xs) (i := i+1) (by omega) (fun j _ _ => lost j (by omega) (by omega))
    have here := lost i (by omega) (by omega)
    constructor
    · intro trace
      cases trace with
      | stop fail => cases ((empty found plain typed (by omega) here).mp fail).2
      | next step tail =>
        obtain ⟨rfl,eq⟩ := (empty found plain typed (by omega) here).mp step
        cases eq
        obtain ⟨eq,last,e⟩ := (next _).mp tail
        exact ⟨eq,by rw [last,List.replicate_succ],e⟩
    · rintro ⟨eq,parts,e⟩
      rw [parts,List.replicate_succ]
      exact .next ((empty found plain typed (by omega) here).mpr ⟨rfl,rfl⟩)
        ((next _).mpr ⟨eq,rfl,e⟩)

end Ecma262.Runtime.TypedJoin

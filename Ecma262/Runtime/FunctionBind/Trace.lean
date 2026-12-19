module

public import Ecma262.Runtime.FunctionBind.Effects

@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h mid after z final : Heap} {obj target : ObjectId}
  {boundThis recv : Value} {before args : List Value} {c : Cell} {n : Number}
  {p : Option ObjectId} {ctor : Bool} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

def Created (δ : Dispatch) (target : ObjectId) (boundThis : Value) (before : List Value)
    (h mid : Heap) (obj : ObjectId) (p : Option ObjectId) (ctor : Bool) : Prop :=
  ∃ z c, method δ target .getProto h z (.ok p) ∧ z.objects target = some c ∧
    c.constructor = ctor ∧ z.objects obj = none ∧
    mid = z.set obj (fresh p ctor target boundThis before)

theorem created_iff :
    create δ target boundThis before h mid (.ok obj) ↔
      ∃ p ctor, Created δ target boundThis before h mid obj p ctor := by
  rw [← run_create,run,create_iff]
  constructor
  · rintro (⟨_,_,bad⟩|⟨_,_,_,_,proto,live,free,rfl,eq⟩)
    · contradiction
    · cases eq; exact ⟨_,_,_,_,proto,live,rfl,free,rfl⟩
  · rintro ⟨_,_,_,_,proto,live,rfl,free,rfl⟩
    exact .inr ⟨_,_,_,_,proto,live,free,rfl,rfl⟩

theorem Created.live (start : Created δ target boundThis before h mid obj p ctor) :
    mid.objects obj = some (fresh p ctor target boundThis before) := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := start; exact Heap.get_set ..

theorem create_error :
    create δ target boundThis before h final (.error e) ↔
      method δ target .getProto h final (.error e) := by
  rw [← run_create,run,create_iff]; simp

def name (δ : Dispatch) (target : ObjectId) :=
  method δ target (.get (key "name") (.object target))

/-- No global heap purity hypothesis. In both clauses only the fresh
identity must be private, and only successful callbacks must leave that
cell untouched. The unrestricted equation is run_bind_function. -/
structure Private (δ : Dispatch) (target : ObjectId) (boundThis : Value) (before : List Value)
    (h : Heap) : Prop where
  onLength : ∀ {mid obj p ctor after n},
    Created δ target boundThis before h mid obj p ctor →
    length δ target before.length mid after (.ok n) →
    after.objects obj = some (fresh p ctor target boundThis before)
  onName : ∀ {mid obj p ctor after n z v},
    Created δ target boundThis before h mid obj p ctor →
    length δ target before.length mid after (.ok n) →
    name δ target (after.set obj (sized (fresh p ctor target boundThis before) n)) z (.ok v) →
    z.objects obj = some (sized (fresh p ctor target boundThis before) n)

/-- Outcomes in the order an observer can see them. On name lookup,
length is already installed. Even an abrupt lookup retains that update. -/
inductive Trace (δ : Dispatch) (target : ObjectId) (boundThis : Value)
    (before : List Value) (h : Heap) : Heap → Outcome Value → Prop where
  | proto {final : Heap} {e : Abrupt}
      (fail : method δ target .getProto h final (.error e)) : Trace δ target boundThis before h final (.error e)
  | measure {mid final : Heap} {obj : ObjectId} {p : Option ObjectId} {ctor : Bool} {e : Abrupt}
      (start : Created δ target boundThis before h mid obj p ctor)
      (fail : length δ target before.length mid final (.error e)) :
      Trace δ target boundThis before h final (.error e)
  | lookup {mid after final : Heap} {obj : ObjectId} {p : Option ObjectId} {ctor : Bool}
      {n : Number} {e : Abrupt}
      (start : Created δ target boundThis before h mid obj p ctor)
      (measured : length δ target before.length mid after (.ok n))
      (intact : after.objects obj = some (fresh p ctor target boundThis before))
      (fail : name δ target (after.set obj (sized (fresh p ctor target boundThis before) n))
        final (.error e)) :
      Trace δ target boundThis before h final (.error e)
  | returned {mid after z : Heap} {obj : ObjectId} {p : Option ObjectId} {ctor : Bool}
      {n : Number} {v : Value} {s : JSString}
      (start : Created δ target boundThis before h mid obj p ctor)
      (measured : length δ target before.length mid after (.ok n))
      (intact : after.objects obj = some (fresh p ctor target boundThis before))
      (read : name δ target (after.set obj (sized (fresh p ctor target boundThis before) n))
        z (.ok v))
      (still : z.objects obj = some (sized (fresh p ctor target boundThis before) n))
      (pref : s.val = prefixed (rawName v)) :
      Trace δ target boundThis before h (z.set obj (named (sized (fresh p ctor target boundThis before) n) s))
        (.ok (.object obj))

theorem Trace.bound (tr : Trace δ target boundThis before h final (.ok recv)) :
    ∃ obj ctor, recv = .object obj ∧ Bound final obj target boundThis before ctor := by
  cases tr with
  | returned =>
    exact ⟨_,_,rfl,⟨_,Heap.get_set ..,rfl,rfl,rfl,rfl⟩⟩

theorem Trace.run (tr : Trace dispatch target boundThis before h final out)
    (live : h.objects target = some c) (yes : c.callable = true) :
    Runs dispatch h (functionBind (.object target) boundThis before) final out := by
  change ReferenceRecords.run dispatch _ _ _ _
  rw [run_bind_function,callable live yes]
  cases tr with
  | proto fail => exact .inr ⟨_,create_error.mpr fail,rfl⟩
  | measure start fail =>
    exact .inl ⟨_,_,created_iff.mpr ⟨_,_,start⟩,.inr ⟨_,fail,rfl⟩⟩
  | lookup start measured intact fail =>
    refine .inl ⟨_,_,created_iff.mpr ⟨_,_,start⟩,.inl ⟨_,_,measured,?_⟩⟩
    refine .inl ⟨_,(),?_,.inr ⟨_,fail,rfl⟩⟩
    rw [length_written intact]; exact ⟨rfl,rfl⟩
  | returned start measured intact read still pref =>
    refine .inl ⟨_,_,created_iff.mpr ⟨_,_,start⟩,.inl ⟨_,_,measured,?_⟩⟩
    refine .inl ⟨_,(),?_,.inl ⟨_,_,read,.inl ⟨_,(),?_,rfl,rfl⟩⟩⟩
    · rw [length_written intact]; exact ⟨rfl,rfl⟩
    · exact (name_written still).mpr ⟨_,pref,rfl,rfl⟩

theorem trace_iff (live : h.objects target = some c) (yes : c.callable = true)
    (preserved : Private dispatch target boundThis before h) :
    Runs dispatch h (functionBind (.object target) boundThis before) final out ↔
      Trace dispatch target boundThis before h final out := by
  refine ⟨?_,fun tr => tr.run live yes⟩
  change ReferenceRecords.run dispatch _ _ _ _ → _
  rw [run_bind_function,callable live yes]
  rintro (⟨_,_,made,next⟩|⟨_,error,rfl⟩)
  · obtain ⟨_,_,start⟩ := created_iff.mp made
    rcases next with ⟨_,_,measured,more⟩|⟨_,error,rfl⟩
    · have intact := preserved.onLength start measured
      rcases more with ⟨_,_,update,read⟩|⟨_,update,rfl⟩
      · rw [length_written intact] at update
        obtain ⟨rfl,_⟩ := update
        rcases read with ⟨_,_,get,result⟩|⟨_,fail,rfl⟩
        · have still := preserved.onName start measured get
          rcases result with ⟨_,_,set,rfl,rfl⟩|⟨_,set,rfl⟩
          · obtain ⟨_,pref,rfl,_⟩ := (name_written still).mp set
            exact .returned start measured intact get still pref
          · obtain ⟨_,_,_,bad⟩ := (name_written still).mp set
            contradiction
        · exact .lookup start measured intact fail
      · rw [length_written intact] at update
        cases update.2
    · exact .measure start error
  · exact .proto (create_error.mp error)

end Ecma262.Runtime.FunctionBind

module

public import Ecma262.Runtime.BufferResize.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferResize
open ReferenceRecords
open BufferConstructors.Resize (fallback)
open BigIntAudit.Width (index)
open DateAudit (extract)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {o : ObjectId} {r : Realm} {v recv : Value}
  {h m f : Heap} {n cap : Nat} {b : BufferSlots} {c : Cell}

def Ready (recv : Value) (h : Heap) (o : ObjectId) :=
  recv = .object o ∧ ∃ b cap, available h o b ∧ b.maxByteLength = some cap ∧ b.isShared = false

def Refused (recv : Value) (h : Heap) :=
  match recv with
  | .object o => ∃ c, h.objects o = some c ∧
      ∀ b, c.buffer = some b → b.maxByteLength = none ∨ b.isShared = true
  | _ => True

theorem available_iff :
    available h o b ↔ ∃ c, h.objects o = some c ∧ c.buffer = some b := by
  simp only [available,BufferHook.slots,Option.bind_eq_some_iff]

private theorem gate_object (obj : ObjectId) :
    gate (.object obj) h f out ↔ ∃ c, h.objects obj = some c ∧ f = h ∧
      out = (if c.buffer.any (fun b => b.maxByteLength.isSome && !b.isShared) then .ok obj
        else .error (.fault .typeError)) := by
  rw [gate,ArgumentAudit.expectObject,followed_success]
  cases found : h.objects obj with
  | none => simp [followed,objectSlot,found]
  | some c =>
    simp [followed,objectSlot,found,and_assoc]
    cases slot : c.buffer with
    | none => rfl
    | some b =>
      cases cap : b.maxByteLength <;> cases kind : b.isShared <;> simp [cap,kind,success,ReferenceRecords.failure]

theorem gate_ok :
    gate recv h f (.ok o) ↔ f = h ∧ Ready recv h o := by
  cases recv <;> try solve | simp [gate,ArgumentAudit.expectObject,followed_failure,Ready,
    ReferenceRecords.failure]
  rename_i obj
  rw [gate_object]
  constructor
  · rintro ⟨c,seen,rfl,ok⟩
    split at ok
    · cases ok
      rename_i granted
      obtain ⟨b,slot,cap,kind⟩ : ∃ b, c.buffer = some b ∧ b.maxByteLength.isSome = true ∧
          b.isShared = false := by cases slot : c.buffer <;> simp [slot] at granted ⊢ <;> assumption
      obtain ⟨k,lim⟩ := Option.isSome_iff_exists.mp cap
      exact ⟨rfl,rfl,b,k,available_iff.mpr ⟨c,seen,slot⟩,lim,kind⟩
    · contradiction
  · rintro ⟨rfl,same,b,k,present,lim,kind⟩
    cases same
    obtain ⟨c,seen,slot⟩ := available_iff.mp present
    exact ⟨c,seen,rfl,by simp [slot,lim,kind]⟩

theorem gate_error :
    gate recv h f (.error e) ↔ f = h ∧ e = .fault .typeError ∧ Refused recv h := by
  cases recv <;> try solve | simp [gate,ArgumentAudit.expectObject,followed_failure,Refused,
    ReferenceRecords.failure]
  rename_i obj
  rw [gate_object]
  cases found : h.objects obj with
  | none => simp [Refused,found]
  | some c =>
    cases slot : c.buffer with
    | none => simp [Refused,found,slot]
    | some b =>
      cases cap : b.maxByteLength <;> cases kind : b.isShared <;>
        simp [Refused,found,slot,cap,kind]

def Passed (δ : Dispatch) (r : Realm) (recv v : Value) (h m : Heap) (o : ObjectId) (n : Nat) :=
  Ready recv h o ∧ index δ r v h m (.ok n) ∧
    ∃ b cap, available m o b ∧ b.detached = false ∧ b.maxByteLength = some cap ∧ n ≤ cap

theorem success_iff :
    effect δ r recv v h f (.ok result) ↔
      ∃ m o n, Passed δ r recv v h m o n ∧
        ((hook δ o n m f (.ok true) ∧ result = .undefined) ∨
          ∃ z, hook δ o n m z (.ok false) ∧ Runs δ z (fallback o n) f (.ok result)) := by
  simp only [effect,followed_ok,gate_ok,live]
  constructor
  · rintro ⟨_,o,⟨rfl,ready⟩,m,n,indexed,_,_,⟨b,present,rfl,eq⟩,checked⟩
    cases eq
    rw [guard] at checked
    split at checked
    · cases checked.2
    obtain ⟨_,cap,⟨_,limit,rfl,same⟩,next⟩ := followed_ok.mp checked
    cases same
    split at next
    · cases next.2
    obtain ⟨z,done,call,rest⟩ := followed_ok.mp next
    refine ⟨_,o,n,⟨ready,indexed,_,cap,present,Bool.eq_false_iff.mpr (by assumption),
      limit,by omega⟩,?_⟩
    cases done
    · exact .inr ⟨_,call,rest⟩
    · obtain ⟨rfl,eq⟩ := rest
      exact .inl ⟨call,Except.ok.inj eq⟩
  · rintro ⟨m,o,n,⟨ready,indexed,b,cap,present,attached,limit,bound⟩,more⟩
    refine ⟨h,o,⟨rfl,ready⟩,m,n,indexed,m,b,⟨b,present,rfl,rfl⟩,?_⟩
    rw [guard,attached,ite_eq_right (by decide)]
    refine followed_ok.mpr ⟨m,cap,⟨cap,limit,rfl,rfl⟩,?_⟩
    rw [ite_eq_right (Nat.not_lt.mpr bound),resize,followed_ok]
    rcases more with ⟨done,rfl⟩|⟨z,go,tail⟩
    · exact ⟨_,true,done,rfl,rfl⟩
    · exact ⟨_,false,go,tail⟩

end Ecma262.Runtime.BufferResize

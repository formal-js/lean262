module

public import Ecma262.Runtime.BufferConstructors
public import Ecma262.Runtime.ProxyAudit.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferTransfer
open BufferConstructors ReferenceRecords StandardObjects
open TemplateAudit (Exact)
open WeakConstructors (Entry enter)
open Memory (Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h m z : Heap} {o t p fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv len : Value} {args : List Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {n i cap : Nat} {limit : Option Nat}
    {keep : Bool} {xs : Bytes} {err : Abrupt}
local notation "dispatch" => ecmaDispatch base opts host policy

open DataBlocks (create zeros)

/-- Only the unforgeable intrinsic prototype property is needed in
the heap after length conversion. No species lookup occurs. -/
def Intrinsic (r : Realm) (h : Heap) : Prop :=
  ∃ c, h.objects r.arrayBufferConstructor = some c ∧ c.flavor = .builtin (.arrayBufferCtor false) ∧
    c.base.own (key "prototype") = some (constant.data (.object r.arrayBufferProto))

theorem intrinsic (ins : Record r h false access) : Intrinsic r h := by
  obtain ⟨c,found,_,tag,_⟩ := ins.constructor.live
  have prop := ins.forward
  simp only [own,found,Option.bind_some] at prop
  exact ⟨_,found,tag,prop⟩

theorem Intrinsic.entered (ok : Intrinsic r h) (fn : ObjectId) : Intrinsic r (enter h r fn) := ok

theorem Intrinsic.read (ok : Intrinsic r h) :
    Exact dispatch h (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto)
      h r.arrayBufferProto := by
  obtain ⟨c,found,tag,prop⟩ := ok
  have lookup : Exact dispatch h (get r.arrayBufferConstructor (key "prototype"))
      h (.object r.arrayBufferProto) := by
    apply ProxyAudit.exact_data found _ prop
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  intro last out
  simp only [getPrototypeFromConstructor,Bind.bind,ProxyAudit.exact_bind lookup]
  exact ArrayInstances.done_iff

/-- Exact point of each allocation decision. On failure the fresh
identity may exist without a byte block, or with the first block
already initialized but without its maximum assigned. -/
def allocated (δ : Dispatch) (r : Realm) (n : Nat) (limit : Option Nat) : Effect ObjectId :=
  fun h z out =>
    if limit.any (n > ·) then z = h ∧ out = .error (.fault .rangeError)
    else ∃ t, h.objects t = none ∧
      let p := r.arrayBufferProto
      let pending := h.set t (blank p false limit)
      if n < 2^53 ∧ δ.host.canAllocate pending n false = true then
        let initialized := staged h t p n limit
        if limit.any (fun cap => !δ.host.canAllocate initialized cap false) then
          z = initialized ∧ out = .error (.fault .rangeError)
        else z = ready h t p n limit ∧ out = .ok t
      else z = pending ∧ out = .error (.fault .rangeError)

private theorem fresh {k : ObjectId → Program α} :
    Runs δ h (Program.bind (alloc c) k) z out ↔
      ∃ t, h.objects t = none ∧ Runs δ (h.set t c) (k t) z out := by
  change run δ _ _ _ _ ↔ _
  rw [run_bind,run_alloc,followed]
  constructor
  · rintro (⟨_,_,⟨t,free,rfl,eq⟩,tail⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,free,tail⟩
  · rintro ⟨_,free,tail⟩
    exact .inl ⟨_,_,⟨_,free,rfl,rfl⟩,tail⟩

private theorem stage (found : h.objects t = some c) (names : List String) :
    Exact δ h (initializeBuffer t b names) (Sharing.Allocation.assign h t c b names) () := by
  intro z res
  simp only [Sharing.Allocation.assign_iff,found,Option.some.injEq,exists_eq_left']

theorem Intrinsic.allocation (ok : Intrinsic r h) :
    Runs dispatch h (allocateArrayBuffer r r.arrayBufferConstructor n limit) z out ↔
      allocated dispatch r n limit h z out := by
  unfold allocateArrayBuffer allocated
  split
  · exact EnvironmentRecords.finish_iff
  simp only [Bind.bind,ordinaryCreateFromConstructor,Program.bind_assoc,ProxyAudit.exact_bind ok.read,
    ordinaryObjectCreateWithSlots,fresh]
  refine exists_congr fun target => and_congr_right fun free => ?_
  let pending := h.set target (blank r.arrayBufferProto false limit)
  change Runs dispatch pending (Program.bind (createByteDataBlock n) _) z out ↔ _
  let init := staged h target r.arrayBufferProto n limit
  have first : Exact dispatch pending (initializeBuffer target (localSlots n none)
      (bufferSlotNames false false)) init () := stage (Heap.get_set ..) _
  by_cases room : n < 2^53 ∧ (dispatch).host.canAllocate pending n false = true
  · have can : Exact dispatch pending (createByteDataBlock n) pending (.localBytes (zeros n)) :=
      fun _ _ => (create n).trans (by rw [ite_eq_left room])
    unfold localSlots at first
    rw [ProxyAudit.exact_bind can,ProxyAudit.exact_bind first,ite_eq_left room]
    cases limit with
    | none => exact EnvironmentRecords.finish_iff
    | some k =>
      have second : Exact dispatch init
          (initializeBuffer target (localSlots n (some k)) ["ArrayBufferMaxByteLength"])
          (ready h target r.arrayBufferProto n (some k)) () := stage (Heap.get_set ..) _
      unfold localSlots at second
      simp only [Conventions.steps_iff]
      simp only [reserve_iff,Option.any_some]
      rw [show staged h target r.arrayBufferProto n (some k) = init from rfl]
      by_cases reserve : (dispatch).host.canAllocate init k false = true
      · simp only [reserve,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
        constructor
        · rintro ⟨_,_,⟨rfl,rfl⟩,tail⟩
          simp only [Conventions.continueWith,ProxyAudit.exact_bind second] at tail
          exact EnvironmentRecords.finish_iff.mp tail
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,_,⟨rfl,rfl⟩,second.run.bind_normal .done⟩
      · simp only [Bool.eq_false_iff.mpr reserve,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
        constructor
        · rintro ⟨_,_,⟨rfl,rfl⟩,tail⟩
          exact EnvironmentRecords.finish_iff.mp tail
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,_,⟨rfl,rfl⟩,.done⟩
  · rw [ite_eq_right room,Conventions.steps_iff]
    simp only [create,ite_eq_right room]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,tail⟩
      exact EnvironmentRecords.finish_iff.mp tail
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,⟨rfl,rfl⟩,.done⟩

end Ecma262.Runtime.BufferTransfer

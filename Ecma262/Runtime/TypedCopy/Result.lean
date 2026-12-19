module

public import Ecma262.Runtime.TypedCopy.Species
public import Ecma262.Runtime.ViewConstructorsWitness

@[expose] public section

namespace Ecma262.Runtime.TypedCopy
open ReferenceRecords Sharing TypedIndex
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {obj src ctor : ObjectId}
    {args : List Value} {size n : Nat} {w : TypedWitness} {view : TypedArraySlots}

theorem slots_ok :
    slots obj h f (.ok view) ↔ f = h ∧ ∃ c, h.objects obj = some c ∧ c.typedArray = some view := by
  rw [slots,followed_ok]
  constructor
  · rintro ⟨_,c,⟨d,live,rfl,eq⟩,result⟩
    cases eq
    cases ty : c.typedArray <;> rw [ty] at result
    · cases result.2
    next v =>
      obtain ⟨rfl,eq⟩ := result
      cases eq
      exact ⟨rfl,_,live,ty⟩
  · rintro ⟨rfl,c,live,ty⟩
    exact ⟨_,c,⟨c,live,rfl,rfl⟩,by rw [ty]; exact ⟨rfl,rfl⟩⟩

theorem sampled (run : Runs δ h (makeTypedArrayWithBufferWitnessRecord obj .sc) f (.ok w)) :
    f.objects = h.objects ∧ w.obj = obj ∧ slots obj f f (.ok w.view) := by
  obtain ⟨mid,v,read,tail0⟩ := Allocation.split run
  have ok : slots obj h mid (.ok v) := by rw [← run_slots (δ := δ)]; exact read
  obtain ⟨rfl,c,found,typed⟩ := slots_ok.mp ok
  obtain ⟨_,b,backing,rest⟩ := Allocation.split tail0
  obtain ⟨rfl,_⟩ := ViewConstructors.slots_frame backing
  split at rest
  · cases rest
    exact ⟨rfl,rfl,slots_ok.mpr ⟨rfl,c,found,typed⟩⟩
  · obtain ⟨_,_,size,tail⟩ := Allocation.split rest
    have frame := (ViewConstructors.length_frame size).1
    cases tail
    exact ⟨frame,rfl,slots_ok.mpr ⟨rfl,c,by rw [frame]; exact found,typed⟩⟩

theorem validated (ok : Runs δ h (validateTypedArray (.object obj) .sc) f (.ok w)) :
    f.objects = h.objects ∧ w.obj = obj ∧ slots obj f f (.ok w.view) ∧
      w.outOfBounds = false := by
  change Runs _ _ (validateTypedArrayBounds obj .sc) _ _ at ok
  obtain ⟨_,u,read,rest⟩ := Allocation.split ok
  split at rest
  · cases rest
  next bound =>
    cases rest
    obtain ⟨frame,id,slots⟩ := sampled read
    exact ⟨frame,id,slots,Bool.eq_false_iff.mpr bound⟩

theorem construct_ok :
    constructView δ ctor args h f (.ok obj) ↔
      ∃ m w, method δ ctor (.construct args ctor) h m (.ok obj) ∧
        Runs δ m (validateTypedArray (.object obj) .sc) f (.ok w) ∧
        tooShort w.length args = false := by
  simp only [constructView,checked,followed_ok]
  constructor
  · rintro ⟨mid,x,call,_,w,check,result⟩
    split at result
    · cases result.2
    next big =>
      obtain ⟨rfl,eq⟩ := result
      cases eq
      exact ⟨mid,w,call,check,Bool.eq_false_iff.mpr big⟩
  · rintro ⟨mid,w,call,check,size⟩
    exact ⟨mid,obj,call,_,w,check,by rw [size]; exact ⟨rfl,rfl⟩⟩

theorem construct_error :
    constructView δ ctor args h f (.error e) ↔
      method δ ctor (.construct args ctor) h f (.error e) ∨
      ∃ m obj, method δ ctor (.construct args ctor) h m (.ok obj) ∧
        (Runs δ m (validateTypedArray (.object obj) .sc) f (.error e) ∨
          ∃ w, Runs δ m (validateTypedArray (.object obj) .sc) f (.ok w) ∧
            tooShort w.length args = true ∧ e = .fault .typeError) := by
  simp only [constructView,checked,followed_error]
  apply or_congr_right
  apply exists_congr
  intro mid
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · rintro ⟨_,w,check,result⟩
    split at result
    next small =>
      obtain ⟨rfl,eq⟩ := result
      exact ⟨w,check,small,Except.error.inj eq⟩
    · cases result.2
  · rintro ⟨w,check,small,rfl⟩
    exact ⟨_,w,check,by rw [small]; exact ⟨rfl,rfl⟩⟩

theorem construct_size (small : n ≤ 2^53)
    (result : constructView δ ctor [.number (.ofInt n)] h f (.ok obj)) :
    ∃ w : TypedWitness, w.obj = obj ∧ slots obj f f (.ok w.view) ∧
      w.outOfBounds = false ∧ n ≤ w.length := by
  obtain ⟨_,w,_,check,large⟩ := construct_ok.mp result
  obtain ⟨_,same,view,inBounds⟩ := validated check
  exact ⟨w,same,view,inBounds,Nat.le_of_not_gt (fun lt =>
    Bool.noConfusion (large.symm.trans ((exact_test small).mpr lt)))⟩

theorem species_ok : species δ r src args h f (.ok obj) ↔
    ∃ original m ctor dest,
      slots src h h (.ok original) ∧
      PromiseAudit.species δ r src (r.typedConstructor original.element) h m (.ok ctor) ∧
      constructView δ ctor args m f (.ok obj) ∧ slots obj f f (.ok dest) ∧
      dest.element.big = original.element.big := by
  simp only [species,followed_ok]
  constructor
  · rintro ⟨_,v,source,_,ctor,selected,_,x,created,_,dst,target,result⟩
    obtain ⟨rfl,_⟩ := slots_ok.mp source
    obtain ⟨rfl,_⟩ := slots_ok.mp target
    split at result
    next kind =>
      obtain ⟨rfl,eq⟩ := result
      cases eq
      exact ⟨v,_,ctor,dst,source,selected,created,target,beq_iff_eq.mp kind⟩
    · cases result.2
  · rintro ⟨v,_,ctor,dst,source,selected,created,target,kind⟩
    exact ⟨_,v,source,_,ctor,selected,_,_,created,_,_,target,by rw [kind,beq_self_eq_true]; exact ⟨rfl,rfl⟩⟩

end Ecma262.Runtime.TypedCopy

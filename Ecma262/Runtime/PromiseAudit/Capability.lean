module

public import Ecma262.Runtime.PromiseAudit.Constructor

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords
open ArgumentAudit (expectObject run_object_required)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {r : Realm} {ctor : Value} {cap : PromiseCapability}

def extract (obj : ObjectId) : PromiseRecord → Effect PromiseCapability
  | .executor resolve reject =>
    followed (slot Cell.callable resolve) fun first =>
    if first then
      followed (slot Cell.callable reject) fun second =>
      if second then
        followed (expectObject resolve) fun a =>
        followed (expectObject reject) fun b =>
        success ⟨obj,a,b⟩
      else ReferenceRecords.failure .typeError
    else ReferenceRecords.failure .typeError
  | _ => unavailable

def capability (δ : Dispatch) (r : Realm) (ctor : Value) : Effect PromiseCapability :=
  followed (slot Cell.constructor ctor) fun ctorOK =>
  if ctorOK then
    followed (expectObject ctor) fun fn =>
    followed (fresh (.executor .undefined .undefined)) fun id =>
    followed (run δ (createPromiseClosure r (.executor id) 2)) fun executor =>
    followed (method δ fn (.construct [.object executor] fn)) fun obj =>
    followed (lookup id) (extract obj)
  else ReferenceRecords.failure .typeError

theorem run_capability : run δ (newPromiseCapability r ctor) = capability δ r ctor := by
  simp only [newPromiseCapability,capability,Bind.bind,pure,Runtime.construct,
    Option.getD_none,run_bind,run_constructor,run_if,run_raise,run_object_required,
    run_new,run_invoke,run_lookup]
  apply congrArg (followed _)
  funext ok
  cases ok
  · rfl
  simp only [ite_true]
  repeat' (apply congrArg (followed _); funext x)
  cases x <;> first | exact run_missing | skip
  simp only [extract,run_bind,run_callable,run_if,run_raise,run_object_required,run_done]

def Has (h : Heap) (test : Cell → Bool) (o : ObjectId) :=
  ∃ c, h.objects o = some c ∧ test c = true

theorem positive {t : Cell → Bool} {v : Value} :
    slot t v h f (.ok true) ↔ f = h ∧ ∃ o, v = .object o ∧ Has h t o := by
  cases v <;> simp only [slot,success,followed_ok,objectSlot,Has] <;> simp <;> grind

theorem extract_ok {obj : ObjectId} {p : PromiseRecord} :
    extract obj p h f (.ok cap) ↔
    f = h ∧ cap.promise = obj ∧ p = .executor (.object cap.resolve) (.object cap.reject) ∧
      Has h Cell.callable cap.resolve ∧ Has h Cell.callable cap.reject := by
  cases p <;> try simp only [extract,unavailable,reduceCtorEq,and_false,false_and]
  constructor
  · rintro (⟨_,test,a,rest⟩|⟨_,_,bad⟩)
    · cases test
      · exact absurd rest.2 (by intro bad; contradiction)
      obtain ⟨rfl,_,rfl,first⟩ := positive.mp a
      obtain ⟨_,test,b,last⟩ := followed_ok.mp rest
      cases test
      · exact absurd last.2 (by intro bad; contradiction)
      obtain ⟨rfl,_,rfl,second⟩ := positive.mp b
      simp only [ite_true,expectObject,followed_success,success,Except.ok.injEq] at last
      obtain ⟨rfl,rfl⟩ := last
      exact ⟨rfl,rfl,rfl,first,second⟩
    · contradiction
  · rintro ⟨rfl,rfl,eq,first,second⟩
    cases eq
    exact .inl ⟨_,true,positive.mpr ⟨rfl,_,rfl,first⟩,
      .inl ⟨_,true,positive.mpr ⟨rfl,_,rfl,second⟩,
        .inl ⟨_,_,⟨rfl,rfl⟩,.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩⟩⟩⟩

/-- Every successful capability comes from the actual Construct result
and two callable objects read after that call. Conversely a constructor
providing those objects suffices. No promise brand is required of its
return value, and the two callbacks need not be distinct. -/
theorem capability_iff :
    Runs δ h (newPromiseCapability r ctor) f (.ok cap) ↔
      ∃ fn id mid executor,
        ctor = .object fn ∧ Has h Cell.constructor fn ∧ h.promiseRecords id = none ∧
        Runs δ (store h id (.executor .undefined .undefined))
          (createPromiseClosure r (.executor id) 2) mid (.ok executor) ∧
        Runs δ mid (construct fn [.object executor]) f (.ok cap.promise) ∧
        f.promiseRecords id = some (.executor (.object cap.resolve) (.object cap.reject)) ∧
        Has f Cell.callable cap.resolve ∧ Has f Cell.callable cap.reject := by
  change run δ _ _ _ _ ↔ _
  rw [run_capability,capability,followed_ok]
  constructor
  · rintro ⟨_,ok,valid,rest⟩
    cases ok
    · exact absurd rest.2 (by intro bad; contradiction)
    obtain ⟨rfl,fn,rfl,live⟩ := positive.mp valid
    simp only [ite_true,expectObject,followed_success] at rest
    obtain ⟨_,id,⟨_,free,rfl,eq⟩,rest⟩ := followed_ok.mp rest
    cases eq
    obtain ⟨mid,executor,made,rest⟩ := followed_ok.mp rest
    obtain ⟨_,obj,constructed,rest⟩ := followed_ok.mp rest
    obtain ⟨_,_,⟨p,found,rfl,eq⟩,last⟩ := followed_ok.mp rest
    cases eq
    obtain ⟨rfl,rfl,rfl,a,b⟩ := extract_ok.mp last
    exact ⟨fn,id,mid,executor,rfl,live,free,made,Conventions.method_iff.mpr constructed,found,a,b⟩
  · rintro ⟨fn,id,mid,executor,rfl,live,free,made,constructed,found,a,b⟩
    refine ⟨h,true,positive.mpr ⟨rfl,_,rfl,live⟩,?_⟩
    simp only [ite_true,expectObject,followed_success]
    exact .inl ⟨_,id,⟨_,free,rfl,rfl⟩,.inl ⟨_,_,made,
      .inl ⟨_,_,Conventions.method_iff.mp constructed,
      .inl ⟨_,_,⟨_,found,rfl,rfl⟩,extract_ok.mpr ⟨rfl,rfl,rfl,a,b⟩⟩⟩⟩⟩

end Ecma262.Runtime.PromiseAudit

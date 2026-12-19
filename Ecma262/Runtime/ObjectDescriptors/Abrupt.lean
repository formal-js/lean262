module

public import Ecma262.Runtime.ObjectDescriptors.Define

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}


theorem collect_append (ks ls : List Key) (ds : Records) :
    collect δ r p (ks ++ ls) ds =
      followed (collect δ r p ks ds) (collect δ r p ls) := by
  induction ks generalizing ds with
  | nil => simp only [List.nil_append,collect,followed_success]
  | cons k ks ih =>
    rw [List.cons_append,collect,collect,followed_assoc]
    apply congrArg (followed _)
    funext current
    split
    · simp only [followed_assoc,ih]
    · exact ih _

/-- A failure at a visited key comes from one of the three operations in
step 4. Getting the value and converting it both require a live enumerable
descriptor. The heap saved on failure includes the failing operation. -/
theorem one_key_error {k : Key} {ds : Records} {err : Abrupt} :
    collect δ r p [k] ds h final (.error err) ↔
    method δ p (.own k) h final (.error err) ∨
    ∃ m prop, method δ p (.own k) h m (.ok (some prop)) ∧ prop.enumerable = true ∧
      (method δ p (.get k (.object p)) m final (.error err) ∨
       ∃ n v, method δ p (.get k (.object p)) m n (.ok v) ∧
          attributes δ r v n final (.error err)) := by
  rw [collect,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨m,(_|prop),own,rest⟩
    · simp [collect,success] at rest
    · cases e : prop.enumerable <;>
        simp [Option.any,e,followed_error,collect,success] at rest
      exact ⟨m,prop,own,e,rest⟩
  · rintro ⟨m,prop,own,e,rest⟩
    refine ⟨m,some prop,own,?_⟩
    simpa [Option.any,e,followed_error,collect,success] using rest

theorem collect_error {ks : List Key} {ds : Records} {err : Abrupt} :
    collect δ r p ks ds h final (.error err) ↔
    ∃ before k after m ds', ks = before ++ k :: after ∧
      collect δ r p before ds h m (.ok ds') ∧
      collect δ r p [k] ds' m final (.error err) := by
  constructor
  · induction ks generalizing ds h with
    | nil => simp [collect,success]
    | cons k ks ih =>
      rw [show k :: ks = [k] ++ ks from rfl,collect_append,followed_error]
      rintro (bad|⟨m,ds',first,rest⟩)
      · exact ⟨[],k,ks,h,ds,rfl,⟨rfl,rfl⟩,bad⟩
      obtain ⟨xs,l,ys,n,ls,rfl,prev,bad⟩ := ih rest
      refine ⟨[k] ++ xs,l,ys,n,ls,by simp,?_,bad⟩
      rw [collect_append]
      exact .inl ⟨m,ds',first,prev⟩
  · rintro ⟨xs,k,ys,m,ds',rfl,prev,bad⟩
    rw [collect_append]
    refine .inl ⟨m,ds',prev,?_⟩
    rw [show k :: ys = [k] ++ ys from rfl,collect_append]
    exact .inr ⟨err,bad,rfl⟩

/-- Complete fault partition for the abstract operation, before public
error materialization. Only the last branch reaches the target through
DefinePropertyOrThrow. Source getters may of course affect it themselves. -/
theorem batch_error {properties : Value} {err : Abrupt} :
    Runs δ h (objectDefineProperties r o properties) final (.error err) ↔
    objectFor r properties h final (.error err) ∨
    ∃ m p, objectFor r properties h m (.ok p) ∧
      (method δ p .ownKeys m final (.error err) ∨
      ∃ n ks, method δ p .ownKeys m n (.ok ks) ∧
        (collect δ r p ks [] n final (.error err) ∨
        ∃ t ds, collect δ r p ks [] n t (.ok ds) ∧ commit δ o ds t final (.error err))) := by
  change run _ _ _ _ _ ↔ _
  simp only [run_batch,batch,followed_error]


/-- These four observations abstract over arbitrary getter and Proxy
effects, including heaps modified by earlier attribute reads. -/
def dataReads (δ : Dispatch) (obj : ObjectId) (h m : Heap)
    (v : Option Value) : Prop :=
  ∃ h₁ h₂ h₃ e c w,
    field δ obj (key "enumerable") h h₁ (.ok e) ∧
    field δ obj (key "configurable") h₁ h₂ (.ok c) ∧
    field δ obj (key "value") h₂ h₃ (.ok v) ∧
    field δ obj (key "writable") h₃ m (.ok w)

/-- Failure to validate the getter stops before even HasProperty("set"). -/
theorem invalid_getter {v : Option Value}
    (prior : dataReads δ o h mid v)
    (bad : field δ o (key "get") mid final (.ok (some .null))) :
    Runs δ h (toPropertyDescriptor r (.object o)) final (.error (.fault .typeError)) := by
  obtain ⟨h₁,h₂,h₃,e,c,w,he,hc,hv,hw⟩ := prior
  change run _ _ _ _ _
  rw [run_attributes,attributes]
  refine .inl ⟨_,_,he,.inl ⟨_,_,hc,.inl ⟨_,_,hv,.inl ⟨_,_,hw,?_⟩⟩⟩⟩
  exact .inr ⟨.fault .typeError,.inl ⟨_,_,bad,rfl,rfl⟩,rfl⟩

/-- Once both a value and a present undefined getter have been read,
a mixed-descriptor TypeError is inevitable *if* setter lookup succeeds.
An earlier abrupt setter lookup takes precedence and its effects survive. -/
theorem setter_precedes_conflict {v : Value} {afterGet : Heap} {err : Abrupt}
    (prior : dataReads δ o h mid (some v))
    (got : field δ o (key "get") mid afterGet (.ok (some .undefined)))
    (bad : field δ o (key "set") afterGet final (.error err)) :
    Runs δ h (toPropertyDescriptor r (.object o)) final (.error err) := by
  obtain ⟨h₁,h₂,h₃,e,c,w,he,hc,hv,hw⟩ := prior
  change run _ _ _ _ _
  rw [run_attributes,attributes]
  refine .inl ⟨_,_,he,.inl ⟨_,_,hc,.inl ⟨_,_,hv,.inl ⟨_,_,hw,?_⟩⟩⟩⟩
  refine .inl ⟨afterGet,some none,.inl ⟨_,_,got,rfl,rfl⟩,?_⟩
  exact .inr ⟨err,.inr ⟨err,bad,rfl⟩,rfl⟩

theorem mixed_after_setter {v : Value} {afterGet : Heap} {s : Option Accessor}
    (prior : dataReads δ o h mid (some v))
    (got : field δ o (key "get") mid afterGet (.ok (some .undefined)))
    (readSet : access δ o (key "set") afterGet final (.ok s)) :
    Runs δ h (toPropertyDescriptor r (.object o)) final (.error (.fault .typeError)) := by
  obtain ⟨h₁,h₂,h₃,e,c,w,he,hc,hv,hw⟩ := prior
  change run _ _ _ _ _
  rw [run_attributes,attributes]
  refine .inl ⟨_,_,he,.inl ⟨_,_,hc,.inl ⟨_,_,hv,.inl ⟨_,_,hw,?_⟩⟩⟩⟩
  refine .inl ⟨afterGet,some none,.inl ⟨_,_,got,rfl,rfl⟩,?_⟩
  exact .inl ⟨_,_,readSet,rfl,rfl⟩

end Ecma262.Runtime.ObjectDescriptors

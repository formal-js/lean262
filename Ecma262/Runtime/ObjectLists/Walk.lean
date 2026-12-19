module

public import Ecma262.Runtime.DestructuringAudit.Object

@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ArgumentAudit

/-- A fixed ordered list of inputs. Each operation receives the state
and heap after all earlier operations on this same list. -/
def walk (step : α → β → Effect β) : List α → β → Effect β
  | [], s => success s
  | k :: ks, s => followed (step k s) (walk step ks)

variable {step : α → β → Effect β} {s t : β} {h f : Heap} {e : Abrupt}

theorem cut (step : α → β → Effect β) (xs ys : List α) (s : β) :
    walk step (xs ++ ys) s = followed (walk step xs s) (walk step ys) := by
  induction xs generalizing s with
  | nil => simp only [List.nil_append,walk,followed_success]
  | cons k xs ih =>
    simp only [List.cons_append,walk,followed_assoc]
    exact congrArg (followed _) (funext ih)

theorem visit {xs ys : List α} {k : α} :
    walk step (xs ++ k :: ys) s h f (.ok t) ↔
      ∃ before a after b, walk step xs s h before (.ok a) ∧
        step k a before after (.ok b) ∧ walk step ys b after f (.ok t) := by
  rw [cut,followed_ok]
  simp only [walk,followed_ok]
  constructor
  · rintro ⟨_,_,prior,_,_,atKey,rest⟩
    exact ⟨_,_,_,_,prior,atKey,rest⟩
  · rintro ⟨_,_,_,_,prior,atKey,rest⟩
    exact ⟨_,_,prior,_,_,atKey,rest⟩

/-- An abrupt walk consists of a successful prefix and one failing
operation. No condition is imposed on the omitted suffix, and effects
of both the prefix and the failing operation are retained. -/
theorem interrupted {xs : List α} :
    walk step xs s h f (.error e) ↔
      ∃ pre k suffix mid a, xs = pre ++ k :: suffix ∧
        walk step pre s h mid (.ok a) ∧ step k a mid f (.error e) := by
  constructor
  · induction xs generalizing h s with
    | nil => simp [walk,success]
    | cons k ks ih =>
      rw [walk,followed_error]
      rintro (stop|⟨_,_,first,more⟩)
      · exact ⟨[],k,ks,h,s,rfl,⟨rfl,rfl⟩,stop⟩
      obtain ⟨pre,z,rest,mid,a,rfl,before,bad⟩ := ih more
      exact ⟨k :: pre,z,rest,mid,a,rfl,followed_ok.mpr ⟨_,_,first,before⟩,bad⟩
  · rintro ⟨pre,k,rest,_,_,rfl,prior,bad⟩
    rw [cut,followed_error]
    exact .inr ⟨_,_,prior,followed_error.mpr (.inl bad)⟩

end Ecma262.Runtime.ObjectLists

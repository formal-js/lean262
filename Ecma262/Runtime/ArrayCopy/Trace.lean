module

public import Ecma262.Runtime.ArrayCopy.Copy

@[expose] public section

namespace Ecma262.Runtime.ArrayCopy
open ArraySplice ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The number of new positions is one for a non-spread item or the
entire observed length for a spread item, including all absent indices. -/
inductive Added (δ : Dispatch) (r : Realm) (a : ObjectId) :
    Value → Nat → Heap → Heap → Nat → Prop
  | single (flag : spreadable δ r item h m (.ok false)) (space : n < 2^53-1)
      (put : act δ (.insert a n item) m z (.ok ())) : Added δ r a item n h z 1
  | spread (flag : spreadable δ r (.object x) h m (.ok true))
      (length : RegExpReplaceAudit.readLength δ r x lengthKey m y (.ok len))
      (space : n + len < 2^53)
      (copied : Prefix δ (range x a 0 n len) y z) : Added δ r a (.object x) n h z len

inductive Consumed (δ : Dispatch) (r : Realm) (a : ObjectId) :
    List Value → Nat → Heap → Heap → List Nat → Prop
  | nil : Consumed δ r a [] n h h []
  | cons (one : Added δ r a item n h m count) (rest : Consumed δ r a xs (n+count) m z ns) :
      Consumed δ r a (item::xs) n h z (count::ns)

variable {δ : Dispatch} {r : Realm} {a : ObjectId} {h z : Heap} {item : Value}
  {n k count : Nat} {xs : List Value} {ns : List Nat}

theorem part_ok : part δ r a item n h z (.ok k) ↔
    ∃ width, Added δ r a item n h z width ∧ k = n+width := by
  unfold part; rw [followed_ok]
  constructor
  · rintro ⟨m,flag,got,itemRun⟩
    cases flag
    · simp only [Bool.false_eq_true,ite_false] at itemRun
      split at itemRun
      · cases itemRun.2
      next low =>
        obtain ⟨u,⟨⟩,put,rfl,eq⟩ := followed_ok.mp itemRun
        exact ⟨1,.single got (Nat.lt_of_not_ge low) put,Except.ok.inj eq⟩
    · simp only [ite_true] at itemRun
      split at itemRun
      · obtain ⟨y,len,length,copy⟩ := followed_ok.mp itemRun
        split at copy
        · cases copy.2
        next space =>
          obtain ⟨_,⟨⟩,steps,rfl,eq⟩ := followed_ok.mp copy
          exact ⟨len,.spread got length (by omega) (steps_ok.mp steps),Except.ok.inj eq⟩
      · exact False.elim itemRun
  · rintro ⟨w,added,rfl⟩
    cases added with
    | single flag space put =>
      refine ⟨_,false,flag,?_⟩
      simp only [Bool.false_eq_true,ite_false,ite_eq_right (Nat.not_le_of_lt space)]
      exact .inl ⟨_,(),put,rfl,rfl⟩
    | spread flag length space copied =>
      refine ⟨_,true,flag,?_⟩
      simp only [ite_true,followed_ok]
      refine ⟨_,_,length,?_⟩
      split
      · omega
      · exact .inl ⟨_,(),steps_ok.mpr copied,rfl,rfl⟩

theorem Consumed.bounds (done : Consumed δ r a xs n h z ns) (initial : n < 2^53) :
    ns.length = xs.length ∧ n + ns.sum < 2^53 := by
  induction done with
  | nil => simp [initial]
  | cons one _ ih =>
    simp only [List.length_cons,List.sum_cons]
    cases one <;> obtain ⟨size,limit⟩ := ih (by omega) <;> omega

/-- Concatenation returns the species-selected object only after an
explicit length Set, regardless of what its constructor returned. -/
theorem collected :
    collect δ r a xs n h z (.ok v) ↔
      ∃ ns m, Consumed δ r a xs n h m ns ∧
        act δ (.length a (n+ns.sum)) m z (.ok ()) ∧ v = .object a := by
  induction xs generalizing h n with
  | nil =>
    rw [collect,finish,followed_ok]
    constructor
    · rintro ⟨_,_,length,rfl,eq⟩
      exact ⟨[],_,.nil,length,Except.ok.inj eq⟩
    · rintro ⟨_,_,prior,length,rfl⟩
      cases prior
      exact ⟨_,(),length,rfl,rfl⟩
  | cons x xs ih =>
    rw [collect,followed_ok]
    constructor
    · rintro ⟨_,_,first,tail⟩
      obtain ⟨_,one,rfl⟩ := part_ok.mp first
      obtain ⟨_,_,all,length,rfl⟩ := ih.mp tail
      refine ⟨_,_,.cons one all,?_,rfl⟩
      simpa only [List.sum_cons,Nat.add_assoc] using length
    · rintro ⟨_,_,all,length,rfl⟩
      cases all with
      | cons one tail =>
        refine ⟨_,_,part_ok.mpr ⟨_,one,rfl⟩,ih.mpr ⟨_,_,tail,?_,rfl⟩⟩
        simpa only [List.sum_cons,Nat.add_assoc] using length

/-- All effects through the first failing item are retained. If every
item succeeded then only the final Set can still fail. -/
theorem failed : collect δ r a xs n h z (.error e) ↔
    (∃ before item after ns m, xs = before ++ item::after ∧
      Consumed δ r a before n h m ns ∧ part δ r a item (n+ns.sum) m z (.error e)) ∨
    (∃ ns m, Consumed δ r a xs n h m ns ∧ act δ (.length a (n+ns.sum)) m z (.error e)) := by
  induction xs generalizing h n with
  | nil =>
    rw [collect,finish,followed_error]
    constructor
    · rintro (bad|⟨_,_,_,_,eq⟩)
      · exact .inr ⟨[],_,.nil,bad⟩
      · cases eq
    · rintro (⟨_,_,_,_,_,eq,_⟩|⟨_,_,prior,bad⟩)
      · simp at eq
      · cases prior; exact .inl bad
  | cons x xs ih =>
    rw [collect,followed_error]
    constructor
    · rintro (bad|⟨_,_,first,rest⟩)
      · exact .inl ⟨[],x,xs,[],h,rfl,.nil,bad⟩
      obtain ⟨_,one,rfl⟩ := part_ok.mp first
      rcases ih.mp rest with ⟨ys,q,ts,_,_,rfl,done,bad⟩|⟨_,_,done,bad⟩
      · refine .inl ⟨x::ys,q,ts,_,_,rfl,.cons one done,?_⟩
        simpa only [List.sum_cons,Nat.add_assoc] using bad
      · refine .inr ⟨_,_,.cons one done,?_⟩
        simpa only [List.sum_cons,Nat.add_assoc] using bad
    · rintro (⟨ys,q,ts,_,_,eq,done,bad⟩|⟨_,_,done,bad⟩)
      · cases done with
        | nil => cases eq; exact .inl bad
        | cons one rest =>
          cases eq
          refine .inr ⟨_,_,part_ok.mpr ⟨_,one,rfl⟩,ih.mpr (.inl ⟨_,_,_,_,_,rfl,rest,?_⟩)⟩
          simpa only [List.sum_cons,Nat.add_assoc] using bad
      · cases done with
        | cons one rest =>
          refine .inr ⟨_,_,part_ok.mpr ⟨_,one,rfl⟩,ih.mpr (.inr ⟨_,_,rest,?_⟩)⟩
          simpa only [List.sum_cons,Nat.add_assoc] using bad

end Ecma262.Runtime.ArrayCopy

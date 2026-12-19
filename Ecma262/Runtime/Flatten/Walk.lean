module

public import Ecma262.Runtime.Flatten.Visit

@[expose] public section

namespace Ecma262.Runtime.Flatten
open ArrayFn Conventions
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The recursive specification. A child has its own length snapshot.
The child receives no mapper and its returned index is the parent's
next target index. Exceptions bypass the parent's remaining indices. -/
inductive Walk (δ : Dispatch) (r : Realm) (t : ObjectId) :
    Heap → Frame → Nat → Heap → Outcome Nat → Prop
  | done {f : Frame} (stop : f.len ≤ f.index) : Walk δ r t h f n h (.ok n)
  | abrupt {f : Frame} (active : f.index < f.len)
      (fail : Runs δ h (visit r t f n) z (.error e)) :
      Walk δ r t h f n z (.error e)
  | hole {f : Frame} (active : f.index < f.len)
      (missing : Runs δ h (visit r t f n) m (.ok .skip))
      (rest : Walk δ r t m (advance f) n z out) : Walk δ r t h f n z out
  | write {f : Frame} (active : f.index < f.len)
      (emit : Runs δ h (visit r t f n) m (.ok .write))
      (rest : Walk δ r t m (advance f) (n+1) z out) : Walk δ r t h f n z out
  | descend {f : Frame} (active : f.index < f.len)
      (into : Runs δ h (visit r t f n) m (.ok (.descend o len depth)))
      (child : Walk δ r t m (nested o len depth) n u (.ok k))
      (rest : Walk δ r t u (advance f) k z out) : Walk δ r t h f n z out
  | propagate {f : Frame} (active : f.index < f.len)
      (into : Runs δ h (visit r t f n) m (.ok (.descend o len depth)))
      (child : Walk δ r t m (nested o len depth) n z (.error e)) :
      Walk δ r t h f n z (.error e)

def Whole (δ : Dispatch) (r : Realm) (t : ObjectId) :
    List Frame → Heap → Nat → Heap → Outcome Nat → Prop
  | [],h,n,z,out => z = h ∧ out = .ok n
  | f::fs,h,n,z,out =>
    (∃ m k, Walk δ r t h f n m (.ok k) ∧ Whole δ r t fs m k z out) ∨
      (∃ e, Walk δ r t h f n z (.error e) ∧ out = .error e)

variable {δ : Dispatch} {r : Realm} {t : ObjectId} {n k : Nat}
  {f : Frame} {fs : List Frame} {h m z : Heap} {out : Outcome Nat}

theorem prepend (active : f.index < f.len)
    (visitRun : Runs δ h (visit r t f n) m (.ok a))
    (tail : Whole δ r t (resume n f fs a).2 m (resume n f fs a).1 z out) :
    Whole δ r t (f::fs) h n z out := by
  rw [Whole]
  cases a with
  | skip =>
    rw [resume] at tail
    change Whole δ r t (advance f::fs) m n z out at tail
    rw [Whole] at tail
    rcases tail with ⟨u,k,ok,after⟩ | ⟨e,bad,rfl⟩
    · exact .inl ⟨u,k,.hole active visitRun ok,after⟩
    · exact .inr ⟨e,.hole active visitRun bad,rfl⟩
  | write =>
    change Whole δ r t (advance f::fs) m (n+1) z out at tail
    rw [Whole] at tail
    rcases tail with ⟨u,k,ok,after⟩ | ⟨e,bad,rfl⟩
    · exact .inl ⟨u,k,.write active visitRun ok,after⟩
    · exact .inr ⟨e,.write active visitRun bad,rfl⟩
  | descend o len d =>
    change Whole δ r t (nested o len d::advance f::fs) m n z out at tail
    rw [Whole] at tail
    rcases tail with ⟨u,k,child,after⟩ | ⟨e,bad,rfl⟩
    · rw [Whole] at after
      rcases after with ⟨v,j,ok,last⟩ | ⟨e,bad,rfl⟩
      · exact .inl ⟨v,j,.descend active visitRun child ok,last⟩
      · exact .inr ⟨e,.descend active visitRun child bad,rfl⟩
    · exact .inr ⟨e,.propagate active visitRun bad,rfl⟩

/-- Interpret the concrete stack at every intermediate state, even
when execution terminates abruptly below several recursive calls. -/
theorem unroll (steps : Repeats δ h (n,fs) (flattenStep r t) z out) :
    Whole δ r t fs h n z out := by
  refine EnvironmentRecords.iterate
    (fun x s y a => Whole δ r t s.2 x s.1 y a) ?_ ?_ ?_ steps
  · rintro x y ⟨i,stack⟩ v last
    cases stack with
    | nil =>
      change Runs δ x (.done (.inr i : State ⊕ Nat)) y (.ok (.inr v)) at last
      cases last
      exact ⟨rfl,rfl⟩
    | cons a rest =>
      by_cases stop : a.len ≤ a.index
      · simp only [flattenStep,stop,↓reduceIte] at last
        cases last
      rw [step (Nat.lt_of_not_ge stop),question_iff] at last
      rcases last with ⟨_,_,_,impossible⟩ | ⟨_,_,impossible⟩ <;> cases impossible
  · rintro x y ⟨i,stack⟩ e fail
    cases stack with
    | nil =>
      change Runs δ x (.done (.inr i : State ⊕ Nat)) y (.error e) at fail
      cases fail
    | cons a rest =>
      by_cases stop : a.len ≤ a.index
      · simp only [flattenStep,stop,↓reduceIte] at fail
        cases fail
      have active := Nat.lt_of_not_ge stop
      rw [step active,question_iff] at fail
      rcases fail with ⟨_,_,_,impossible⟩ | ⟨_,bad,eq⟩
      · cases impossible
      · cases eq; exact .inr ⟨_,.abrupt active bad,rfl⟩
  · rintro x y u ⟨i,stack⟩ next result one ih
    cases stack with
    | nil =>
      change Runs δ x (.done (.inr i : State ⊕ Nat)) y (.ok (.inl next)) at one
      cases one
    | cons a rest =>
      by_cases stop : a.len ≤ a.index
      · simp only [flattenStep,stop,↓reduceIte] at one
        cases one
        exact .inl ⟨_,_,.done stop,ih⟩
      have active := Nat.lt_of_not_ge stop
      rw [step active,question_iff] at one
      rcases one with ⟨_,act,ok,done⟩ | ⟨_,_,impossible⟩
      · cases done
        exact prepend active ok ih
      · cases impossible

def Continue (δ : Dispatch) (r : Realm) (t : ObjectId) (fs : List Frame)
    (m z : Heap) (result out : Outcome Nat) : Prop :=
  match result with
  | .ok k => Repeats δ m (k,fs) (flattenStep r t) z out
  | .error e => z = m ∧ out = .error e

theorem graft (walk : Walk δ r t h f n m result)
    (cont : Continue δ r t fs m z result out) :
    Repeats δ h (n,f::fs) (flattenStep r t) z out := by
  induction walk generalizing fs with
  | done stop =>
    apply Repeats.more _ cont
    simp only [flattenStep,stop,↓reduceIte]
    exact .done
  | abrupt active fail =>
    obtain ⟨rfl,rfl⟩ := cont
    apply Repeats.abrupt
    rw [step active]
    exact fail.bind_abrupt
  | hole active missing _ next =>
    refine Repeats.more ?_ (next cont)
    rw [step active]
    exact missing.bind_normal .done
  | write active emit _ next =>
    refine Repeats.more ?_ (next cont)
    rw [step active]
    exact emit.bind_normal .done
  | descend active into _ _ inner next =>
    refine Repeats.more ?_ (inner (fs := _ :: fs) (next cont))
    rw [step active]
    exact into.bind_normal .done
  | propagate active into _ inner =>
    rename_i frame _
    refine Repeats.more ?_ (inner (fs := advance frame :: fs) cont)
    rw [step active]
    exact into.bind_normal .done

theorem flatten_iff {source : ObjectId} {len : Nat} {d : Depth} {mapper : Option (Value × Value)} :
    Runs δ h (flattenIntoArray r t source len n d mapper) z out ↔
      Walk δ r t h {source,len,depth := d,mapper} n z out := by
  rw [flattenIntoArray,repeat_iff]
  constructor
  · intro run
    have tree := unroll run
    rw [Whole] at tree
    rcases tree with ⟨_,_,done,tail⟩ | ⟨_,bad,rfl⟩
    · rw [Whole] at tail
      obtain ⟨rfl,rfl⟩ := tail
      exact done
    · exact bad
  · intro tree
    apply graft tree
    cases out with
    | ok => exact .stop .done
    | error => exact ⟨rfl,rfl⟩

end Ecma262.Runtime.Flatten

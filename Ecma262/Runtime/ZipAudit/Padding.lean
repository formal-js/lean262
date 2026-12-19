module

public import Ecma262.Runtime.ZipAudit.Setup

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {obj : ObjectId} {its : List IteratorRecord} {it : IteratorRecord}
    {δ : Dispatch} {h final : Heap} {result : List Value} {keys : List Key}

/-- Pad until the requested arity, closing the padding iterator exactly
when it has not yet signalled exhaustion. This includes zero inputs. -/
def fill (r : Realm) (its : List IteratorRecord) (it : IteratorRecord) : Nat → Program (List Value)
  | 0 => do
    ifAbruptCloseIterators r its (it.close r (.ok ()))
    return []
  | n+1 => do
    match ← ifAbruptCloseIterators r its (it.takeValue r) with
    | none => return List.replicate (n+1) .undefined
    | some v => return v :: (← fill r its it n)

private def padLoop (r : Realm) (its : List IteratorRecord) (it : IteratorRecord)
    (out : List Value) (rest : List IteratorRecord) : Program (List Value) := do
  let mut out := out
  for _ in rest do
    let some v ← ifAbruptCloseIterators r its (it.takeValue r) |
      return out ++ List.replicate (its.length - out.length) .undefined
    out := out ++ [v]
  ifAbruptCloseIterators r its (it.close r (.ok ()))
  return out

private theorem padLoop_eq (rest : List IteratorRecord) (out : List Value)
    (n : out.length + rest.length = its.length) :
    padLoop r its it out rest = Program.bind (fill r its it rest.length) fun vs =>
      Program.done (out ++ vs) := by
  induction rest generalizing out with
  | nil =>
    simp only [padLoop,List.forIn_nil, List.length_nil,fill,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    change Program.bind (ifAbruptCloseIterators r its (it.close r (.ok ()))) (fun _ => .done out) = _
    congr 1; funext u; exact congrArg Program.done (List.append_nil _).symm
  | cons first rest ih =>
    simp only [padLoop,List.forIn_cons,List.length_cons,fill,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    congr 1
    funext reply
    cases reply with
    | none =>
      have len : its.length - out.length = rest.length + 1 := by simp at n; omega
      rw [len]; rfl
    | some v =>
      have count : (out ++ [v]).length + rest.length = its.length := by simp at n ⊢; omega
      refine (ih (out ++ [v]) count).trans ?_
      simp only [Program.bind_assoc,List.append_assoc,List.singleton_append]
      rfl

theorem padding (r : Realm) (its : List IteratorRecord) (obj : ObjectId) :
    Zip.padding r its obj =
    Program.bind (ifAbruptCloseIterators r its (getSyncIterator r (.object obj))) fun it =>
      fill r its it its.length := by
  change Program.bind _ (fun it => padLoop r its it [] its) = _
  congr 1
  funext it
  rw [padLoop_eq its [] (by simp)]
  exact bind_done _

theorem fill_length {n : Nat}
    (found : Runs δ h (fill r its it n) final (.ok result)) : result.length = n := by
  induction n generalizing result h with
  | zero =>
    rw [fill] at found
    obtain ⟨_,_,_,done⟩ := normal_iff.mp found
    cases done; rfl
  | succ n ih =>
    rw [fill] at found
    obtain ⟨_,reply,_,more⟩ := normal_iff.mp found
    cases reply with
    | none => cases more; simp
    | some v =>
      obtain ⟨_,_,tail,done⟩ := normal_iff.mp more
      cases done
      exact congrArg Nat.succ (ih tail)

theorem select_length {ks selected : List Key} {seen : List IteratorRecord}
    (aligned : selected.length = seen.length)
    (found : Runs δ h (select r obj selected seen keys) final (.ok (ks,its))) :
    ks.length = its.length := by
  induction keys generalizing selected seen h with
  | nil => cases found; exact aligned
  | cons k keys ih =>
    rw [select] at found
    obtain ⟨_,prop,_,check⟩ := normal_iff.mp found
    split at check
    · obtain ⟨_,item,_,read⟩ := normal_iff.mp check
      split at read
      · exact ih aligned read
      · obtain ⟨_,_,_,more⟩ := normal_iff.mp read
        exact ih (by simp [aligned]) more
    · exact ih aligned check

theorem keyed_length (found : Runs δ h (keyedInputs r obj) final (.ok (keys,its))) :
    keys.length = its.length := by
  rw [keyed] at found
  obtain ⟨_,_,_,more⟩ := normal_iff.mp found
  exact select_length rfl more

/-- The padding pass follows the selected keys in order. Every Get
is guarded by the entire list of iterators rather than a prefix. -/
def padKeys (r : Realm) (p : ObjectId) (its : List IteratorRecord) (out : List Value) :
    List Key → Program (List Value)
  | [] => .done out
  | k :: ks => do
    let v ← ifAbruptCloseIterators r its (get p k)
    padKeys r p its (out ++ [v]) ks

private theorem loop_eq (p : ObjectId) (keys : List Key) (out : List Value) :
    List.mapM.loop (fun k => ifAbruptCloseIterators r its (get p k)) keys out.reverse =
      padKeys r p its out keys := by
  induction keys generalizing out with
  | nil => rw [List.mapM.loop,List.reverse_reverse]; rfl
  | cons k ks ih =>
    rw [List.mapM.loop,padKeys]
    congr 1; funext item
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append]
      using ih (out ++ [item])

theorem padKeys_eq (r : Realm) (p : ObjectId) (its : List IteratorRecord) (keys : List Key) :
    (keys.mapM fun k => ifAbruptCloseIterators r its (get p k)) = padKeys r p its [] keys :=
  loop_eq p keys []

theorem keyed_padding_length {p : ObjectId} {out : List Value}
    (found : Runs δ h (padKeys r p its out keys) final (.ok result)) :
    result.length = out.length + keys.length := by
  induction keys generalizing h out with
  | nil => cases found; rfl
  | cons k keys ih =>
    rw [padKeys] at found
    obtain ⟨_,_,_,tail⟩ := normal_iff.mp found
    rw [ih tail]
    simp; omega

end Ecma262.Runtime.ZipAudit

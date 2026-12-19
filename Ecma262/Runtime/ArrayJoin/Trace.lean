module

public import Ecma262.Runtime.ArrayJoin.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}

variable {read : Nat → Effect JSString} {out : Outcome JSString} {text : JSString}
  {parts : List JSString} {cause : Option Abrupt}

/-- A trace contains the completed fields, including empty fields for
null and undefined. Its last action is either reaching the snapshot
length or the abrupt visit immediately after those fields. -/
inductive Trace (read : Nat → Effect JSString) :
    Nat → Nat → Heap → Heap → List JSString → Option Abrupt → Prop where
  | done {i h : _} : Trace read i 0 h h [] none
  | stop {i n h final err : _} (fail : read i h final (.error err)) : Trace read i (n+1) h final [] (some err)
  | next {i h mid text n final parts cause : _} (step : read i h mid (.ok text))
      (tail : Trace read (i+1) n mid final parts cause) :
      Trace read i (n+1) h final (text :: parts) cause

/-- Exactly the units that must be formed before completion. On an
abrupt visit, the separator of that visit has already been appended. -/
def requiredUnits (sep : JSString) : Nat → List JSString → Option Abrupt → Units
  | _,[],none => []
  | i,[],some _ => before sep i
  | i,x::xs,e => before sep i ++ x.val ++ requiredUnits sep (i+1) xs e

def completion (s : JSString) : Option Abrupt → Outcome JSString
  | none => .ok s
  | some e => .error e

theorem splitBound {u v : Units} (eq : text.val = u ++ v) : u.length < 2^53 := by
  have size := text.property
  rw [eq,List.length_append] at size
  omega

/-- Exact characterization of finite executions including early failure.
No later visit is needed. A final bounded witness suffices for all
intermediate strings since appending never removes a code unit. -/
theorem walk_exact :
    walk read sep i n initial h final out ↔
      ∃ parts cause, ∃ s : JSString, Trace read i n h final parts cause ∧
        s.val = initial.val ++ requiredUnits sep i parts cause ∧ out = completion s cause := by
  induction n generalizing i h initial with
  | zero =>
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨[],none,initial,.done,by simp [requiredUnits],rfl⟩
    · rintro ⟨_,_,s,trace,units,rfl⟩
      cases trace
      have eq : s = initial := Subtype.ext (by simpa only [requiredUnits,List.append_nil] using units)
      cases eq
      exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [walk]
    constructor
    · rintro (⟨m,front,⟨rfl,_,units,eq⟩,rest⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩)
      · cases eq
        rcases rest with ⟨z,x,step,tail⟩ | ⟨e,fail,rfl⟩
        · rcases tail with ⟨_,acc,⟨rfl,_,formed,eq⟩,go⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩
          · cases eq
            obtain ⟨fields,cause,s,trace,correct,last⟩ := ih.mp go
            exact ⟨x::fields,cause,s,.next step trace,by
              simp only [correct,formed,units,requiredUnits,List.append_assoc],last⟩
          · contradiction
        · exact ⟨[],some e,front,.stop fail,units,rfl⟩
      · contradiction
    · rintro ⟨fields,cause,s,trace,units,rfl⟩
      cases trace with
      | stop fail =>
        exact .inl ⟨_,s,⟨rfl,s,units,rfl⟩,.inr ⟨_,fail,rfl⟩⟩
      | @next _ _ _ x _ _ tailFields e step tail =>
        rw [requiredUnits,← List.append_assoc,← List.append_assoc] at units
        let acc : JSString := ⟨_,splitBound units⟩
        let front : JSString := ⟨_,splitBound (text := acc) rfl⟩
        refine .inl ⟨_,front,⟨rfl,front,rfl,rfl⟩,.inl ⟨_,x,step,
          .inl ⟨_,acc,⟨rfl,acc,rfl,rfl⟩,?_⟩⟩⟩
        exact ih.mpr ⟨_,_,s,tail,units,rfl⟩

theorem Trace.count (trace : Trace read i n h final parts cause) :
    match cause with
    | none => parts.length = n
    | some _ => parts.length < n := by
  induction trace with
  | done => rfl
  | stop => simp
  | @next _ _ _ _ _ _ _ why _ _ ih =>
    cases why <;> simp_all

/-- On every completed index there was a Get of that exact decimal
key, including positions that did not have an own property. -/
theorem Trace.access (trace : Trace (visit δ r o name args) i n h final parts cause)
    (safe : i+n ≤ 2^53) (j : Nat) (done : j < parts.length) :
    ∃ pre post after key element, Index.Spelling key (i+j) ∧
      method δ o (.get key (.object o)) pre post (.ok element) ∧
      field δ r name args element post after (.ok parts[j]) := by
  induction trace generalizing j with
  | done | stop => simp at done
  | @next i h mid text n final parts cause step tail ih =>
    cases j with
    | zero =>
      obtain ⟨z,v,get,converted⟩ := followed_ok.mp step
      obtain ⟨k,canonical,read⟩ := (bounded_key (by omega)).mp get
      exact ⟨h,z,mid,k,v,canonical,read,converted⟩
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (by omega) j (by simpa using done)

/-- A failed visit occurs at exactly the first index after the
completed prefix and retains the final heap of that visit. -/
theorem Trace.last_error (trace : Trace read i n h final parts cause)
    (failed : cause = some err) :
    ∃ pre, read (i+parts.length) pre final (.error err) := by
  induction trace with
  | done => contradiction
  | stop fail => cases failed; exact ⟨_,fail⟩
  | next _ _ ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ih failed

theorem rendered (sep : JSString) (xs : List JSString) :
    requiredUnits sep 0 xs none = List.intercalate sep.val (xs.map Subtype.val) := by
  have shift (i : Nat) (x : JSString) (rest : List JSString) :
      requiredUnits sep (i+1) (x::rest) none =
        sep.val ++ List.intercalate sep.val ((x::rest).map Subtype.val) := by
    induction rest generalizing i x with
    | nil => simp [requiredUnits,before]
    | cons y ys ih =>
      rw [requiredUnits,ih]
      simp [before,List.intercalate_cons_cons,List.append_assoc]
  rcases xs with _|⟨x,_|⟨y,ys⟩⟩
  · rfl
  · simp [requiredUnits,before]
  · rw [requiredUnits,shift]
    simp [before,List.intercalate_cons_cons,List.append_assoc]

private theorem widths (sep : JSString) (i : Nat) (xs : List JSString) (why : Option Abrupt) :
    (requiredUnits sep (i+1) xs why).length =
      (xs.map (fun s => s.val.length)).sum + (xs.length + (if why.isSome then 1 else 0)) * sep.val.length := by
  induction xs generalizing i with
  | nil => cases why <;> simp [requiredUnits,before]
  | cons x xs ih =>
    rw [requiredUnits,List.length_append,ih]
    simp only [before,Nat.succ_pos,ite_true,List.length_append,List.map_cons,List.sum_cons,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem length (sep : JSString) (xs : List JSString) :
    (requiredUnits sep 0 xs none).length =
      (xs.map (fun s => s.val.length)).sum + (xs.length - 1) * sep.val.length := by
  cases xs
  · simp [requiredUnits]
  · rw [requiredUnits,List.length_append,widths]
    simp [before,Nat.add_assoc]

theorem abrupt_length (sep : JSString) (xs : List JSString) (e : Abrupt) :
    (requiredUnits sep 0 xs (some e)).length =
      (xs.map (fun s => s.val.length)).sum + xs.length * sep.val.length := by
  cases xs
  · simp [requiredUnits,before]
  · rw [requiredUnits,List.length_append,widths]
    simp [before,Nat.add_assoc]

theorem normal :
    Runs δ h (ArrayFn.joinIndexedProperties r o n sep name args) final (.ok text) ↔
      ∃ parts, Trace (visit δ r o name args) 0 n h final parts none ∧
        text.val = List.intercalate sep.val (parts.map Subtype.val) := by
  change run δ _ _ _ _ ↔ _
  rw [run_indexed,walk_exact]
  constructor
  · rintro ⟨xs,_|e,s,trace,units,done⟩ <;> cases done
    exact ⟨_,trace,by simpa only [JSString.empty,List.nil_append,rendered] using units⟩
  · rintro ⟨xs,trace,units⟩
    exact ⟨xs,none,text,trace,by simpa only [JSString.empty,List.nil_append,rendered] using units,rfl⟩

/-- At the first failed visit all earlier coercions have completed.
There are exactly as many separators as completed fields. -/
theorem abrupt :
    Runs δ h (ArrayFn.joinIndexedProperties r o n sep name args) final (.error err) ↔
      ∃ parts, Trace (visit δ r o name args) 0 n h final parts (some err) ∧
        (parts.map (fun s => s.val.length)).sum + parts.length * sep.val.length < 2^53 := by
  change run δ _ _ _ _ ↔ _
  rw [run_indexed,walk_exact]
  constructor
  · rintro ⟨xs,_|e,s,trace,units,done⟩ <;> cases done
    have fit := s.property
    rw [units,List.length_append,abrupt_length] at fit
    exact ⟨xs,trace,by simpa only [JSString.empty,List.length_nil,Nat.zero_add] using fit⟩
  · rintro ⟨xs,trace,fit⟩
    rw [← abrupt_length sep xs err] at fit
    exact ⟨xs,some err,⟨_,fit⟩,trace,rfl,rfl⟩

end Ecma262.Runtime.ArrayJoin

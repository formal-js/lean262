module

public import Ecma262.Runtime.ArrayInstances.Elements
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell}
  {out : Outcome Bool} {r : Realm} {d : Descriptor}

private def commandLaw (h h' : Heap) {α : Type} (op : Command α) (out : Outcome α) : Prop :=
  match op with
  | .readArray o => ∃ c n w, h.objects o = some c ∧ arrayLength c n w ∧
      h' = h ∧ out = .ok (c,n,w)
  | .write o c => h' = h.set o c ∧ out = .ok ()
  | .newObject c => ∃ o, h.objects o = none ∧ h' = h.set o c ∧ out = .ok o
  | _ => True

private theorem command_law {op : Command α} {answer : Outcome α}
    (exec : Executes δ h op h' answer) : commandLaw h h' op answer := by
  cases exec <;> try exact trivial
  · exact ⟨_,_,_,by assumption,by assumption,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨_,by assumption,rfl,rfl⟩

theorem done_iff {a : Outcome α} {answer : Outcome α} :
    Runs δ h (.endWith a) h' answer ↔ h' = h ∧ answer = a := Runs.endWith_iff

theorem alloc_iff {answer : Outcome ObjectId} :
    Runs δ h (alloc c) h' answer ↔
      ∃ o, h.objects o = none ∧ h' = h.set o c ∧ answer = .ok o := by
  constructor
  · intro run
    cases run with
    | step cmd rest => cases rest; exact command_law cmd
  · rintro ⟨o,fresh,rfl,rfl⟩; exact .step (.alloc fresh) .done

theorem write_iff (live : h.objects o = some c) (b : Ordinary) (ok : Bool) :
    Runs δ h (do write o {c with base := b}; return ok) h' out ↔
      h' = h.set o {c with base := b} ∧ out = .ok ok := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := command_law cmd
      exact done_iff.mp rest
  · rintro ⟨rfl,rfl⟩; exact .step (.write live) .done

theorem save_iff (live : h.objects o = some c) (change : Bool × Ordinary) :
    Runs δ h (saveChange o c change) h' out ↔
      h' = (if change.1 then h.set o {c with base := change.2} else h) ∧ out = .ok change.1 := by
  obtain ⟨ok,b⟩ := change
  cases ok
  · exact done_iff
  · exact write_iff live b true

theorem read_iff {k : Cell × Nat × Bool → Program Bool} :
    Runs δ h (Program.bind (.issue (.readArray o)) k) h' out ↔
      ∃ c n w, h.objects o = some c ∧ arrayLength c n w ∧ Runs δ h (k (c,n,w)) h' out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨cell,n,w,live,len,rfl,rfl⟩ := command_law cmd
      exact ⟨cell,n,w,live,len,rest⟩
  · rintro ⟨_,_,_,live,len,run⟩
    exact .step (.readArray live len) run

theorem read_known {k : Cell × Nat × Bool → Program Bool} (live : h.objects o = some c)
    (shape : Shape c.base n x) :
    Runs δ h (Program.bind (.issue (.readArray o)) k) h' out ↔ Runs δ h (k (c,n,x)) h' out := by
  rw [read_iff]
  constructor
  · rintro ⟨cell,m,w,found,len,run⟩
    rw [live] at found
    cases found
    obtain ⟨rfl,rfl⟩ := unique_length shape len.1 len.2
    exact run
  · intro run
    exact ⟨_,_,_,live,⟨shape.bound,shape.length⟩,run⟩

theorem define_nonindex (live : h.objects o = some c) (ne : k ≠ lengthKey)
    (other : Ordinary.arrayIndex k = none) :
    Runs δ h (arrayDefine r o c k d) h' out ↔
      let change := c.base.defineOwnProperty k d
      h' = (if change.1 then h.set o {c with base := change.2} else h) ∧ out = .ok change.1 := by
  simp only [arrayDefine,ne, ↓reduceIte,other]
  exact save_iff live _

theorem define_length_only (live : h.objects o = some c) (shape : Shape c.base n x)
    (no : NoValue d) :
    Runs δ h (arraySetLength r o c d) h' out ↔
      h' = (if permitted d x then
        h.set o {c with base := c.base.put lengthKey (lengthProp n (requested d x))} else h) ∧
      out = .ok (permitted d x) := by
  have eq : arraySetLength r o c d = saveChange o c (c.base.defineOwnProperty lengthKey d) := by
    unfold arraySetLength
    split
    · next v w field => exact False.elim (no v w field)
    · rfl
  rw [eq,save_iff live,no_value shape no]
  cases permitted d x <;> rfl

/-- Every possible run of the indexed case of [[DefineOwnProperty]].
Failure never writes the cell. The length update, if necessary, occurs
after successful validation of the indexed property's descriptor. -/
theorem define_index (live : h.objects o = some c) (shape : Shape c.base n x)
    (idx : Ordinary.arrayIndex k = some i) :
    Runs δ h (arrayDefine r o c k d) h' out ↔
      if i ≥ n ∧ x = false then h' = h ∧ out = .ok false
      else match d.validate c.base.extensible (c.base.own k) with
        | none => h' = h ∧ out = .ok false
        | some p => h' = h.set o {c with base := afterIndex (c.base.put k p) n i} ∧
            out = .ok true := by
  simp only [arrayDefine,not_length idx, ↓reduceIte,idx]
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl, read_known live shape]
  by_cases blocked : i ≥ n ∧ x = false
  · simp only [blocked]
    exact done_iff
  · obtain ⟨ans,val⟩ : ∃ q, d.validate c.base.extensible (c.base.own k) = q := ⟨_,rfl⟩
    cases ans with
    | none => simp only [blocked, ↓reduceIte,Ordinary.defineOwnProperty,val]; exact done_iff
    | some p =>
      simp only [blocked, ↓reduceIte,Ordinary.defineOwnProperty,val]
      exact write_iff live (afterIndex (c.base.put k p) n i) true

/-- The read is of the post-conversion cell. Either conversion can invoke
user code, so no equality between that cell and the original is assumed. -/
def AfterConversions (h : Heap) (o : ObjectId) (d : Descriptor) (w : Option Bool)
    (u z : Number) (h' : Heap) (out : Outcome Bool) : Prop :=
  if u.sameValueZero z then
    ∃ c old x, h.objects o = some c ∧ arrayLength c old x ∧
      let result := resize c.base old x d u.toUint32 w
      h' = h.set o {c with base := result.2} ∧ out = .ok result.1
  else h' = h ∧ out = .error (.fault .rangeError)

/-- Both coercions run in order, subject to abrupt completion.
The comparison uses SameValueZero, so negative zero passes. -/
theorem set_length_iff (fields : d.fields = .data (some v) w) :
    Runs δ h (arraySetLength r o c d) h' out ↔
      (∃ mid u, Runs δ h (interpret (toUint32 r.options v)) mid (.ok u) ∧
        ((∃ next z, Runs δ mid (interpret (toNumber r.options v)) next (.ok z) ∧
          AfterConversions next o d w u z h' out) ∨
        (∃ e, Runs δ mid (interpret (toNumber r.options v)) h' (.error e) ∧ out = .error e))) ∨
      (∃ e, Runs δ h (interpret (toUint32 r.options v)) h' (.error e) ∧ out = .error e) := by
  simp only [arraySetLength,fields,show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl]
  rw [Conventions.question_iff]
  refine or_congr (exists_congr fun mid => exists_congr fun u => and_congr Iff.rfl ?_) Iff.rfl
  rw [Conventions.question_iff]
  refine or_congr (exists_congr fun next => exists_congr fun z => and_congr Iff.rfl ?_) Iff.rfl
  cases eq : u.sameValueZero z
  · simp only [AfterConversions,eq,Bool.false_eq_true, ↓reduceIte]
    exact done_iff
  · simp only [AfterConversions,eq, ↓reduceIte]
    rw [read_iff]
    refine exists_congr fun cell => exists_congr fun n => exists_congr fun x =>
      and_congr_right fun live => and_congr_right' ?_
    exact write_iff live _ _

theorem after_known {u z : Number} (live : h.objects o = some c) (shape : Shape c.base n x)
    (agree : u.sameValueZero z = true) :
    AfterConversions h o d w u z h' out ↔
      let result := resize c.base n x d u.toUint32 w
      h' = h.set o {c with base := result.2} ∧ out = .ok result.1 := by
  rw [AfterConversions,ite_eq_left agree]
  constructor
  · rintro ⟨cell,m,a,found,len,answer⟩
    rw [live] at found
    cases found
    obtain ⟨rfl,rfl⟩ := unique_length shape len.1 len.2
    exact answer
  · intro answer
    exact ⟨_,_,_,live,⟨shape.bound,shape.length⟩,answer⟩

end Ecma262.Runtime.ArrayInstances

module

public import Ecma262.Runtime.SubstitutionAudit.Bounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords
open TemplateAudit (concatenate)
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {matched s : JSString} {pos : Nat} {caps : Captures}
    {obj : ObjectId} {name template : JSString} {tail : Units} {h mid f : Heap}

def group (δ : Dispatch) (r : Realm) (obj : ObjectId) (name : JSString) : Effect JSString :=
  followed (method δ obj (.get (.str name) (.object obj))) fun v =>
    if v = .undefined then success JSString.empty else str δ r v

def angle (name : JSString) (tail : Units) := (36 : Unit16) :: 60 :: (name.val ++ 62 :: tail)

private theorem delimiter (us rest : Units) (free : 62 ∉ us) :
    (us ++ 62 :: rest).idxOf 62 = us.length := by
  induction us with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at free
    simp [List.idxOf_cons,Ne.symm free.1,ih free.2]

theorem named_reference (tail : Units) (free : 62 ∉ name.val) :
    reference δ r matched s pos caps (some obj) 36 (60 :: (name.val ++ 62 :: tail)) =
      followed (group δ r obj name) fun t => success (t.val,name.val.length + 2) := by
  simp only [reference,show (60 : Unit16).val = 60 from rfl,true_and,List.mem_append,List.mem_cons,
    true_or,or_true,ite_true,delimiter _ _ free,List.take_left,namedValue,concat_value,
    followed_success,group,str,followed_assoc]
  apply congrArg (followed _)
  funext v
  split
  · rw [followed_success]
    rfl
  · rfl

theorem expand_named (tail : Units) (free : 62 ∉ name.val) (output : JSString) :
    expand δ r matched s pos caps (some obj) output (angle name tail) =
      followed (group δ r obj name) fun text =>
      followed (concatenate (output.val ++ text.val)) fun acc =>
        expand δ r matched s pos caps (some obj) acc tail := by
  have skip : List.drop (name.val.length + 2) (60 :: (name.val ++ 62 :: tail)) = tail := by
    change List.drop (name.val.length + 1) (name.val ++ 62 :: tail) = tail
    rw [←List.drop_drop,List.drop_left]
    rfl
  rw [angle,expand,named_reference _ free,followed_assoc]
  simp only [followed_success,skip]

/-- Repeated references to the same name require separate Gets. The
first ToString may, for example, redefine that very property. -/
theorem twice (free : 62 ∉ name.val)
    (text : template.val = angle name (angle name [])) :
    run δ (StringFn.getSubstitution r matched s pos caps (some obj) template) =
      followed (group δ r obj name) fun first =>
      followed (group δ r obj name) fun second => concatenate (first.val ++ second.val) := by
  rw [run_substitution,text,expand_named _ free]
  apply congrArg (followed _)
  funext a
  rw [show JSString.empty.val ++ a.val = a.val from rfl,concat_value,followed_success,
    expand_named _ free]
  apply congrArg (followed _)
  funext b
  simp only [expand,ArgumentAudit.followed_done]

theorem group_throw (err : Abrupt) :
    group δ r obj name h f (.error err) ↔
      method δ obj (.get (.str name) (.object obj)) h f (.error err) ∨
      ∃ mid value, method δ obj (.get (.str name) (.object obj)) h mid (.ok value) ∧
        value ≠ .undefined ∧ str δ r value mid f (.error err) := by
  rw [group,followed_error]
  apply or_congr Iff.rfl
  apply exists_congr; intro _
  apply exists_congr; intro value
  apply and_congr Iff.rfl
  split <;> simp [success, *]

theorem first_group_abrupt {err : Abrupt} (free : 62 ∉ name.val)
    (text : template.val = angle name tail)
    (bad : group δ r obj name h f (.error err)) :
    Runs δ h (StringFn.getSubstitution r matched s pos caps (some obj) template) f (.error err) := by
  change run δ _ h f _
  rw [run_substitution,text,expand_named _ free,followed_error]
  exact .inl bad

/-- The count returned by the actual step neither overruns the
remaining input nor allows an empty reference. -/
theorem consumes {named : Option ObjectId} {a : Unit16} {rest us : Units} {count : Nat}
    (work : Runs δ h (StringFn.substitutionStep r matched s pos caps named a rest)
      f (.ok (us,count))) :
    count + 1 ≤ (a :: rest).length ∧
      (rest.drop count).length + (count + 1) = (a :: rest).length := by
  change run δ _ h f _ at work
  rw [run_step] at work
  unfold reference at work
  have bound : count ≤ rest.length := by
    have plain {remaining : Units}
        (ok : success (literal matched s pos caps a remaining) h f (.ok (us,count))) :
        count ≤ remaining.length := by
      have eq := Except.ok.inj ok.2
      have le := literal_width matched s pos caps a remaining
      rwa [←eq] at le
    dsimp only at work
    split at work
    · rename_i o b t
      split at work
      · rename_i yes
        obtain ⟨rfl,eq,present⟩ := yes
        have lt := (close t present).2.2
        simp only [namedValue,followed_ok] at work
        obtain ⟨_,_,_,_,v,_,next⟩ := work
        split at next
        · obtain ⟨_,eq⟩ := next
          cases eq
          simp only [List.length_cons]
          omega
        · obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp next
          cases eq
          simp only [List.length_cons]
          omega
      · exact plain work
    · exact plain work
  simp only [List.length_cons,List.length_drop]
  omega

end Ecma262.Runtime.SubstitutionAudit

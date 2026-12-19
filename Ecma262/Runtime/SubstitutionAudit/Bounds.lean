module

public import Ecma262.Runtime.SubstitutionAudit.Order

@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords
open TemplateAudit (concatenate)
open StringFn (getSubstitution replace matchPositions)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {r : Realm} {s needle template : JSString}
    {replacement : Value} {all : Bool} {h final : Heap} {out : Outcome Value}

theorem rendered_iff {us : Units} : rendered us h final out ↔
    final = h ∧ ∃ t : JSString, t.val = us ∧ out = .ok (.string t) := by
  constructor
  · rintro (⟨_,t,ok,rfl,rfl⟩|⟨_,bad,_⟩)
    · obtain ⟨rfl,eq⟩ := concat_ok.mp ok
      exact ⟨rfl,t,eq,rfl⟩
    · exact absurd bad concat_error
  · rintro ⟨rfl,t,eq,rfl⟩
    exact .inl ⟨_,t,concat_ok.mpr ⟨rfl,eq⟩,rfl,rfl⟩

/-- A prefix and a suffix can never rescue a reference that is
itself too long. Thus the inner representability condition can be
eliminated in favor of a single exact condition on the result. -/
theorem surround (a x b : Units) :
    (followed (concatenate x) fun t => rendered (a ++ t.val ++ b)) = rendered (a ++ x ++ b) := by
  funext h f answer
  apply propext
  constructor
  · rintro (⟨_,t,ok,result⟩|⟨_,bad,_⟩)
    · obtain ⟨rfl,eq⟩ := concat_ok.mp ok
      rwa [eq] at result
    · exact absurd bad concat_error
  · intro result
    obtain ⟨_,t,eq,_⟩ := rendered_iff.mp result
    have bound := t.property
    rw [eq,List.length_append,List.length_append] at bound
    exact .inl ⟨_,⟨x,by omega⟩,concat_ok.mpr ⟨rfl,rfl⟩,result⟩

theorem prefix_render (x b : Units) :
    (followed (concatenate x) fun t => rendered (t.val ++ b)) = rendered (x ++ b) :=
  surround [] x b

def output (s needle template : JSString) : List Nat → Nat → Units
  | [], start => s.val.drop start
  | pos :: rest, start =>
    (s.val.drop start).take (pos - start) ++ units needle s pos [] template.val ++
      output s needle template rest (pos + needle.val.length)

theorem plain_edits (hits : List Nat) (result : JSString) (start : Nat) :
    edits δ r s needle replacement (some template) hits result start =
      rendered (result.val ++ output s needle template hits start) := by
  induction hits generalizing result start with
  | nil =>
    rw [edits,output]
    split
    · rfl
    · rename_i eof
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt eof),List.append_nil,
        rendered,concat_value,followed_success]
  | cons pos rest ih =>
    simp only [edits,output,insert,ih,prefix_render,surround]
    simp only [List.append_assoc]

def result (s needle template : JSString) (all : Bool) :=
  output s needle template (hits s needle all) 0

theorem strings (s needle template : JSString) (all : Bool) :
    run δ (replace r (.string s) (.string needle) (.string template) all) =
      rendered (result s needle template all) := by
  rw [run_replace]
  change (followed (success ()) fun _ =>
    followed (success s) fun a =>
    followed (success needle) fun b =>
    followed (success false) fun yes =>
    if yes then applyHits δ r a b (.string template) none all
    else followed (success template) fun t =>
      applyHits δ r a b (.string template) (some t) all) = _
  simp only [followed_success,Bool.false_eq_true,ite_false,applyHits,plain_edits]
  rfl

theorem strings_iff :
    Runs δ h (replace r (.string s) (.string needle) (.string template) all) final out ↔
      final = h ∧ ∃ t : JSString, t.val = result s needle template all ∧ out = .ok (.string t) := by
  change run δ _ _ _ _ ↔ _
  rw [strings,rendered_iff]

theorem representable :
    (∃ f answer, Runs δ h (replace r (.string s) (.string needle) (.string template) all) f answer)
      ↔ (result s needle template all).length < 2^53 := by
  constructor
  · rintro ⟨_,_,exec⟩
    obtain ⟨_,text,eq,_⟩ := strings_iff.mp exec
    rw [←eq]
    exact text.property
  · intro ok
    exact ⟨h,_,strings_iff.mpr ⟨rfl,⟨_,ok⟩,rfl,rfl⟩⟩

/-- The numbered steps of replace concatenate the prefix, replacement,
and suffix together. The implementation's two bounded appends have the
same exact result domain, including when the prefix already overflows. -/
theorem once (found : First s needle 0 i) (text : JSString) :
    result s needle text false =
      s.val.take i ++ units needle s i [] text.val ++ s.val.drop (i + needle.val.length) := by
  rw [result,hits,first.mpr found]
  change output s needle text [i] 0 = _
  rw [output,output,List.drop_zero,Nat.sub_zero]

theorem double_units (s : JSString) : units s s 0 [] [36,38,36,38] = s.val ++ s.val := by
  rw [units]
  change s.val ++ units s s 0 [] [36,38] = _
  rw [units]
  change s.val ++ (s.val ++ units s s 0 [] []) = _
  rw [units,List.append_nil]

theorem identical (s : JSString) (all : Bool) : hits s s all = [0] := by
  have yes : s.indexOf s 0 = some 0 := first.mpr
    ⟨Nat.le_refl _,⟨by omega,by simp⟩,fun _ _ lt => by omega⟩
  have done : s.indexOf s (0 + max 1 s.val.length) = none := by
    apply absent.mpr
    intro j lo here
    have := here.1
    omega
  cases all
  · simp [hits,yes]
  · simp only [hits,ite_true]
    rw [matchPositions,yes]
    change 0 :: matchPositions s s (0 + max 1 s.val.length) = _
    rw [matchPositions,done]

theorem duplicate (s : JSString) (all : Bool) :
    result s s (lit "$&$&") all = s.val ++ s.val := by
  rw [result,identical,output,output]
  change [] ++ units s s 0 [] [36,38,36,38] ++ s.val.drop (0 + s.val.length) = _
  simp [double_units]

theorem doubled_fits :
    (∃ f answer, Runs δ h (replace r (.string s) (.string s) (.string (lit "$&$&")) all) f answer)
      ↔ s.val.length < 2^52 := by
  rw [representable,duplicate,List.length_append]
  omega

/-- A legal argument to both methods whose ! GetSubstitution and
complete output have no String value. This is a boundary of the
numbered draft algorithms, with no invented RangeError. -/
noncomputable def half : JSString := ⟨List.replicate (2^52) 55296,by rw [List.length_replicate]; decide⟩

theorem overflow (δ : Dispatch) (r : Realm) (h : Heap) (all : Bool) :
    (¬ ∃ f answer, Runs δ h (getSubstitution r half half 0 [] none (lit "$&$&")) f answer) ∧
    (¬ ∃ f answer, Runs δ h (replace r (.string half) (.string half) (.string (lit "$&$&")) all)
      f answer) := by
  rw [fits,doubled_fits]
  have len : half.val.length = 2^52 := List.length_replicate
  change (¬(units half half 0 [] [36,38,36,38]).length < 2^53) ∧ _
  rw [double_units,List.length_append,len]
  omega

end Ecma262.Runtime.SubstitutionAudit

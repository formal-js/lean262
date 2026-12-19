module

public import Ecma262.RegExp.Executable.Image

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Executable
variable {m : Mode} {s : CharSet m}

private def chars (p : m.Character → Prop) (check : ∀ x, Decidable (p x)) :
    View (CharSet.characters p) where
  member
    | [c] => check c
    | [] | _::_::_ => .isFalse (by simp [CharSet.characters])

private def universeView (m : Mode) (ic : Bool) : View (allCharacters m ic) := by
  cases m <;> cases ic <;> try exact chars _ (fun _ => isTrue True.intro)
  exact chars _ fun x =>
    if h : (simpleCaseFolding x).val = x.val then isTrue (Fin.ext h)
    else isFalse fun e => h (congrArg Fin.val e)

def complement (ic : Bool) (v : View s) : View (characterComplement ic s) where
  member xs := by
    letI := (universeView m ic).member xs
    letI := v.member xs
    exact (inferInstance : Decidable ((allCharacters m ic).mem xs ∧ ¬s.mem xs))

def folding (ic : Bool) (v : View s) : View (maybeSimpleCaseFolding ic s) := by
  unfold maybeSimpleCaseFolding
  split
  · exact canonicalImage v
  · exact v

def basic (m : Mode) (ic : Bool) (n : Nat) (s : CharSet m)
    (h : basicClassEscape m ic n = some s) : View s := by
  have digits : View (digitCharacters m) := chars _ (fun _ => inferInstance)
  have spaces : View (spaceCharacters m) := chars _ (fun _ => inferInstance)
  have words : View (wordCharacters m ic) := chars _ (fun _ => inferInstance)
  unfold basicClassEscape at h
  split at h <;> cases h
  · exact digits
  · exact complement ic digits
  · exact spaces
  · exact complement ic spaces
  · exact folding ic words
  · exact complement ic (folding ic words)

open Property.Data

private def compiled (m : Mode) (ic : Bool) (expr : Property.Expression) (s : CharSet m)
    (h : Property.compile m ic expr = some s) : View s := by
  cases expr with
  | loneCategory v =>
    cases found : category v with
    | none => simp [Property.compile,found] at h
    | some p =>
      simp [Property.compile,found] at h
      subst s
      exact chars _ (fun _ => inferInstance)
  | named p v =>
    cases found : Property.namedCharacters p v with
    | none => simp [Property.compile,found] at h
    | some pred =>
      simp [Property.compile,found] at h
      subst s
      exact folding ic (chars _ (fun _ => inferInstance))
  | binary p =>
    cases found : binary p with
    | none => simp [Property.compile,found] at h
    | some pred =>
      simp [Property.compile,found] at h
      subst s
      exact folding ic (chars _ (fun _ => inferInstance))
  | strings p =>
    cases found : emoji p with
    | none => simp [Property.compile,found] at h
    | some pred =>
      cases m <;> simp [Property.compile,found,Property.strings] at h
      subst s
      exact folding ic {member := fun xs =>
        (inferInstance : Decidable (pred (xs.map Fin.val) = true))}

def property (m : Mode) (ic negative : Bool) (text : List Nat) (s : CharSet m)
    (h : propertyEscape m ic negative text = some s) : View s := by
  cases parsed : Property.parse m text with
  | none => simp [propertyEscape,parsed] at h
  | some expr =>
    by_cases bad : (negative && propertyMayContainStrings text) = true
    · simp [propertyEscape,parsed,bad] at h
    cases found : Property.compile m ic expr with
    | none => simp [propertyEscape,parsed,bad,found] at h
    | some set =>
      have v := compiled m ic expr set found
      cases negative <;> simp [propertyEscape,parsed,bad,found] at h
      · subst s; exact v
      · subst s; exact complement ic v

end Ecma262.RegExp.Executable

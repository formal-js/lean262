module

public import Ecma262.RegExp.Reader.Escape.LeafRewrite

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Property.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000

variable {s result : List Nat}

private theorem coverage (ok : List Nat → List Nat → Bool)
    {block : List (String × List Nat)}
    (hit : (block.findSome? fun (name,out) => if spelling name == s then some out else none) = some result)
    (all : block.all fun e => ok (spelling e.1) e.2) : ok s result := by
  induction block with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨name,v⟩ := head
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp all
    rw [List.findSome?_cons] at hit
    dsimp only at hit
    by_cases eq : spelling name = s
    · rw [← eq] at hit ⊢
      simp at hit
      cases hit;exact yes
    rw [ite_eq_right (by simpa using eq)] at hit
    exact ih hit more

/-- Each successful property alias yields a real entry in its generated
Unicode data table. These reductions use the alias and lookup tables
directly, without enumerating code points. -/
theorem category_alias (hit : categoryAlias s = some result) :
    (category result).isSome = true := by
  unfold categoryAlias at hit
  apply coverage (fun _ value => (category value).isSome) hit
  split <;> rfl

theorem string_alias (hit : stringsAlias s = some result) :
    (emoji result).isSome = true ∧ nonbinaryAlias s = none ∧ binaryAlias s = none ∧ 61 ∉ s := by
  have ok : ((emoji result).isSome && (nonbinaryAlias s).isNone &&
      (binaryAlias s).isNone && !s.contains 61) = true := by
    unfold stringsAlias at hit
    apply coverage (fun key value => (emoji value).isSome && (nonbinaryAlias key).isNone &&
      (binaryAlias key).isNone && !key.contains 61) hit
    split <;> rfl
  simpa [and_assoc] using ok

theorem binary_alias (hit : binaryAlias s = some result) :
    (binary result).isSome = true ∧ nonbinaryAlias s = none ∧ stringsAlias s = none := by
  have ok : ((binary result).isSome && (nonbinaryAlias s).isNone &&
      (stringsAlias s).isNone) = true := by
    unfold binaryAlias at hit
    apply coverage (fun key value => (binary value).isSome && (nonbinaryAlias key).isNone &&
      (stringsAlias key).isNone) hit
    split <;> rfl
  simpa [and_assoc] using ok



theorem script_alias (hit : scriptAlias s = some result) :
    (script result).isSome = true ∧ (extensions result).isSome = true := by
  have ok : ((script result).isSome && (extensions result).isSome) = true := by
    unfold scriptAlias at hit
    apply coverage (fun _ value => (script value).isSome && (extensions value).isSome) hit
    split <;> rfl
  exact Bool.and_eq_true_iff.mp ok

end Ecma262.RegExp.Reader.Leaf

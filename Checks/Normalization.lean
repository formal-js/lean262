import Ecma262.Runtime.Normalization

namespace Checks.Normalization
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Normalization Ecma262.Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def composeJamo : List CodePoint → Option CodePoint
  | [l,v] => hangulPair l v
  | [l,v,t] => (hangulPair l v).bind (hangulPair · t)
  | _ => none

theorem hangul_roundtrip (p : CodePoint) (h : 0xac00 ≤ p.val ∧ p.val < 0xd7a4) :
    composeJamo (hangulParts p) = some p := by
  simp only [hangulParts, dite_eq_left h]
  split
  · simp only [composeJamo,hangulPair]
    split
    · simp only [Option.some.injEq,Fin.ext_iff]
      omega
    · omega
  · simp only [composeJamo,hangulPair]
    split
    · simp only [Option.bind]
      split
      · omega
      · split
        · simp only [Option.some.injEq,Fin.ext_iff]
          omega
        · omega
    · omega

theorem insert_perm (p : CodePoint) (xs : List CodePoint) :
    (insertMark p xs).Perm (p :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [insertMark]
    split
    · exact (List.Perm.cons x ih).trans (.swap _ _ _)
    · exact .refl _

theorem order_perm_aux (xs rev : List CodePoint) :
    (xs.foldl (fun acc p => insertMark p acc) rev).Perm (xs.reverse ++ rev) := by
  induction xs generalizing rev with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc]
    exact (ih _).trans ((insert_perm x rev).append_left _)

theorem order_perm (xs : List CodePoint) : (canonicalOrder xs).Perm xs := by
  have h := order_perm_aux xs []
  rw [List.append_nil] at h
  exact (List.reverse_perm _).trans (h.trans (List.reverse_perm _))

theorem composition_key_injective (a b x y : CodePoint)
    (eq : a.val * 1114112 + b.val = x.val * 1114112 + y.val) : a = x ∧ b = y := by
  simp only [Fin.ext_iff]
  omega

theorem equal_class_blocked (p q : CodePoint) (tail : List CodePoint) (eq : ccc q = ccc p) :
    unblocked (q :: tail) p = false := by simp [unblocked,eq]

theorem starter_barrier (p : CodePoint) (h : ccc p = 0) (xs : List CodePoint) :
    insertMark p xs = p :: xs := by cases xs <;> simp [insertMark,h]

theorem nfc_default (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (normalize r (.string ⟨[65,0x30a],by decide⟩) .undefined) h
      (.ok (.string (lit "Å"))) := by
  exact .step .resolve (.step (.string (lit "Å").property) .done)

theorem invalid_form (r : Realm) :
    normalize r (.string JSString.empty) (.string (lit "nfc")) = .raise .rangeError := rfl

theorem mismatch_rejected (r : Realm) (o : ObjectId) :
    validateStringOption r (.object o) .reject none .required = .raise .typeError := rfl

theorem default_bypasses_validation (r : Realm) (s : JSString) :
    validateStringOption r .undefined .reject (some []) (.string s) = .done (some s) := rfl

theorem canonical_and_compatibility :
    normalizePoints .nfc [0xfb03] = [0xfb03] ∧
    normalizePoints .nfkc [0xfb03] = [102,102,105] := by exact ⟨rfl,rfl⟩

theorem recursive_decomposition :
    normalizePoints .nfd [0x1e69] = [0x73,0x323,0x307] := by rfl

theorem composition_exclusion :
    normalizePoints .nfc [0x958] = [0x915,0x93c] := by rfl

theorem stable_order :
    canonicalOrder [0x41,0x301,0x300,0x323,0x42,0x328] =
      [0x41,0x323,0x301,0x300,0x42,0x328] := by rfl

theorem intervening_non_blocker :
    normalizePoints .nfc [0x41,0x316,0x30a] = [0xc5,0x316] := by rfl

theorem lone_surrogate_barrier :
    normalizeUnits .nfc ⟨[0xd800,0x41,0xdfff,0x30a],by decide⟩ =
      [0xd800,0x41,0xdfff,0x30a] := by rfl

end Checks.Normalization

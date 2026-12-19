import Ecma262.Runtime.SubstitutionAudit
import Ecma262.Runtime.Builtins

namespace Checks.SubstitutionAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {r : Realm} {h mid f : Heap} {obj fn : ObjectId} {out : Outcome Value}

theorem builtins (fn : ObjectId) (recv : Value) (args : List Value) (opts : ScriptSyntax.Options) :
    run δ (builtinCall r fn (.stringMethod .replace) recv args opts) =
      algorithm δ r recv (argument args 0) (argument args 1) false ∧
    run δ (builtinCall r fn (.stringMethod .replaceAll) recv args opts) =
      algorithm δ r recv (argument args 0) (argument args 1) true :=
  ⟨method_replace _,method_all _⟩

theorem no_match_symbol (sym : SymbolId) (all : Bool) :
    Runs δ h (StringFn.replace r (.string (lit "a")) (.string (lit "z")) (.symbol sym) all)
      f out ↔ f = h ∧ out = .error (.fault .typeError) := by
  change run δ _ _ _ _ ↔ _
  rw [run_replace]
  change (followed (success ()) fun _ => followed (success (lit "a")) fun s =>
    followed (success (lit "z")) fun n => followed (success false) fun callback =>
    if callback then applyHits δ r s n (.symbol sym) none all else
      followed (ReferenceRecords.failure .typeError) fun t =>
        applyHits δ r s n (.symbol sym) (some t) all) h f out ↔ _
  simp only [followed_success,Bool.false_eq_true,ite_false,followed_failure]
  rfl

theorem earlier_flags_throw (bad : method δ obj (.get (.sym r.matchSymbol) (.object obj))
    h f (.error err)) (v : Value) :
    Runs δ h (StringFn.replace r (.string (lit "a")) (.object obj) v true) f (.error err) :=
  flags_first ⟨rfl,rfl⟩ (.inr ⟨_,.inr ⟨_,bad,rfl⟩,rfl⟩)

theorem twice_reads (a b : JSString)
    (first : method δ obj (.get (.str (lit "n")) (.object obj)) h mid (.ok (.string a)))
    (second : method δ obj (.get (.str (lit "n")) (.object obj)) mid f (.ok (.string b)))
    (fits : (a.val ++ b.val).length < 2^53) :
    Runs δ h (StringFn.getSubstitution r (lit "a") (lit "a") 0 [] (some obj) (lit "$<n>$<n>"))
      f (.ok ⟨a.val ++ b.val,fits⟩) := by
  change run δ _ _ _ _
  rw [twice (name := lit "n") (by decide) rfl]
  have read {h f : Heap} {t : JSString}
      (p : method δ obj (.get (.str (lit "n")) (.object obj)) h f (.ok (.string t))) :
      group δ r obj (lit "n") h f (.ok t) :=
    .inl ⟨f,.string t,p,rfl,rfl⟩
  exact .inl ⟨mid,a,read first,.inl ⟨f,b,read second,concat_ok.mpr ⟨rfl,rfl⟩⟩⟩

theorem combination :
    Runs δ h (StringFn.getSubstitution r (lit "b") (lit "abc") 1 [some (lit "Z"),none] none
      (lit "$01,$12,$2,$00,$3,$&,$$")) h (.ok (lit "Z,Z2,,$00,$3,b,$")) := by
  change run δ _ _ _ _
  rw [no_groups,concat_ok]
  exact ⟨rfl,by decide +kernel⟩

theorem no_groups_continues :
    Runs δ h (StringFn.getSubstitution r (lit "a") (lit "a") 0 [] none (lit "$<$&>")) h
      (.ok (lit "$<a>")) := by
  change run δ _ _ _ _
  rw [no_groups,concat_ok]
  exact ⟨rfl,by decide +kernel⟩

theorem overlong_match :
    Runs δ h (StringFn.getSubstitution r (lit "abcd") (lit "ab") 1 [] none (lit "$'")) h
      (.ok JSString.empty) := by
  change run δ _ _ _ _
  rw [no_groups,concat_ok]
  exact ⟨rfl,by decide +kernel⟩

theorem nonoverlap :
    Runs δ h (stringMethod r .replaceAll (.string (lit "aaaaa"))
      [.string (lit "aa"),.string (lit "X")]) h (.ok (.string (lit "XXa"))) := by
  apply (strings_iff (s := lit "aaaaa") (needle := lit "aa") (template := lit "X")
    (all := true)).mpr
  exact ⟨rfl,lit "XXa",by decide +kernel,rfl⟩

theorem both_surrogates :
    Runs δ h (StringFn.replace r (.string ⟨[55357,56832],by decide⟩) (.string JSString.empty)
      (.string (lit ".")) true) h (.ok (.string ⟨[46,55357,46,56832,46],by decide⟩)) := by
  apply strings_iff.mpr
  refine ⟨rfl,⟨[46,55357,46,56832,46],by decide⟩,?_,rfl⟩
  rw [result,hits,ite_eq_left rfl,empty_positions]
  decide +kernel

theorem exact_limit (r : Realm) (δ : Dispatch) (h : Heap) (all : Bool) :
    let below : JSString := ⟨List.replicate (2^52-1) 0,by rw [List.length_replicate]; decide⟩
    (∃ f answer, Runs δ h (StringFn.replace r (.string below) (.string below)
      (.string (lit "$&$&")) all) f answer) ∧
    (¬ ∃ f answer, Runs δ h (StringFn.replace r (.string half) (.string half)
      (.string (lit "$&$&")) all) f answer) := by
  intro below
  refine ⟨doubled_fits.mpr ?_,(overflow δ r h all).2⟩
  change (List.replicate (2^52-1) (0:Unit16)).length < 2^52
  rw [List.length_replicate]
  decide

/-- After an empty match at position zero has filled the result, the
next preserved unit guarantees overflow. A throw from the second
callback still takes precedence, and no third callback runs. -/
theorem callback_at_limit (h : Heap) (r : Realm) (δ : Dispatch) (fn : ObjectId)
    (full : JSString) (size : full.val.length = 2^53 - 1) :
    edits δ r (lit "ab") JSString.empty (.object fn) none [1,2] full 0 h f out ↔
      ∃ err, insert δ r (lit "ab") JSString.empty (.object fn) none 1 h f (.error err) ∧
        out = .error err := by
  apply preserved_too_long
  rw [size]
  decide

end Checks.SubstitutionAudit

import Ecma262.Runtime.SourceBounds
import Checks.SourceTranslation

namespace Checks.SourceBounds
open Ecma262 Ecma262.Runtime Ecma262.Grammar Runtime.SourceBounds
open SourceCode Conformance

/-- The largest possible decoded String can already have a spelling
longer than the String limit. -/
theorem encoded_length (n : Nat) : ((source n).flatMap UTF16.encode).length = n + 5 := by
  have q : (quoted n).flatMap UTF16.encode = 34 :: tailUnits n := JSONScript.Quoted.encoded_points _
  simp only [source,List.flatMap_cons,List.flatMap_append,q,List.length_append,
    tailUnits,letters,List.length_cons,List.length_replicate]
  change 1 + (n + 1 + 1 + 2) = _
  omega

theorem last_string :
    ∃ p : Quotation (2^53-1), Accepted .script {} (source (2^53-1)) (tree p) ∧
      ∃ s, stringSV (root p) = some s ∧ s.val = letters (2^53-1) := by
  obtain ⟨p,ok,_,_,iff⟩ := literal (2^53-1) {} rfl
  exact ⟨p,ok,iff.mpr (by decide)⟩

theorem first_excess :
    ∃ p : Quotation (2^53), Accepted .script {} (source (2^53)) (tree p) ∧
      stringSV (root p) = none ∧ ¬∃ s : JSString, s.val = letters (2^53) := by
  have universal (n : Nat) (large : 2^53 ≤ n) :
      ∃ p : Quotation n, Accepted .script {} (source n) (tree p) ∧
        stringSV (root p) = none ∧ ¬∃ s : JSString, s.val = letters n := by
    obtain ⟨p,ok,decoded,_,_⟩ := literal n {} rfl
    exact ⟨p,ok,by rw [sv decoded]; simp [fromUnits,letters,Nat.not_lt.mpr large],no_value large⟩
  exact universal _ (Nat.le_refl _)

theorem parsed_even_when_unavailable (p : Profile) (core : p.realm.browser = false)
    (n : Nat) (large : 2^53 ≤ n) (h : Heap) (id : Nat) (fresh : h.scripts id = none) :
    ∃ q : Quotation n, Accepted .script p.features (source n) (tree q) ∧
      (∃ after, Runs p.dispatch h (parseScript p.realm (.points (source n)) none p.opts)
        after (.ok (.ok id)) ∧ after.scripts id = some ⟨p.realm,tree q,none⟩) ∧
      ScriptSyntax.translatedScript p.realm p.opts {annexB := p.realm.browser} (tree q) =
        .ok (body n) ∧
      ∀ start final out, ¬ Runs p.dispatch start ((body n).run p.realm) final out := by
  obtain ⟨q,ok,compiled,record⟩ := stored p core n h none fresh
  exact ⟨q,ok,record,compiled,no_body_evaluation large p.realm p.dispatch⟩

example (r : Realm) :
    Syntax.token r {} .StringLiteral (.token .StringLiteral {text := [34,34]} []) =
      .error .stringLimit := rfl

example (r : Realm) :
    Syntax.token r {strict := true} .StringLiteral
        (.token .StringLiteral {text := [34,92,56,34]}
          [.production .StringLiteral [] (fun _ => false)
            [.production .NonOctalDecimalEscapeSequence [] (fun _ => false) []]]) =
      .error .syntaxError := rfl

theorem empty_string (r : Realm) (cfg : Config) :
    ∃ q : Quotation 0, Syntax.token r cfg .StringLiteral
      (.token .StringLiteral (value 0) [root q]) =
        .ok (Syntax.result (.literal (.string (lit "")))) := by
  obtain ⟨q,_,decoded,valid,_⟩ := literal 0 {} rfl
  exact ⟨q,string_program cfg (value 0) q decoded (valid _)⟩

open Checks.SourceTranslation.Sequence in
/-- A uniform limit on all source would exclude translated programs.
Every additional statement contributes thirteen code points. -/
theorem long_translated (r : Realm) (opts : ScriptSyntax.Options) (bound : Nat) :
    ∃ src t code, bound ≤ List.length src ∧ ASI.RefinedText {} .Script [] src t ∧
      ScriptSyntax.translatedScript {r with browser := false} opts {} t = .ok code := by
  have size (n : Nat) : (Checks.SourceTranslation.Sequence.source n).length = n * 13 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Checks.SourceTranslation.Sequence.source,List.length_append,ih,Nat.succ_mul]
      rfl
  obtain ⟨t,body,parsed,compiled⟩ := Checks.SourceTranslation.Sequence.translated bound r opts
  refine ⟨_,t,body,?_,parsed,compiled⟩
  rw [List.length_cons,size]
  omega

end Checks.SourceBounds

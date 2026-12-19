import Ecma262.RegExp.Executable.Total
import Checks.AnnexAudit
import Checks.RegExpMatcher

namespace Checks.ExecutableTotal
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Executable
open Ecma262.Runtime (lit)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Missing syntax gives no matcher, even when a total compiler is
available. It cannot turn into ordinary match failure. -/
theorem failed_requests (m : Mode) (annex : Bool) (record : Record m) (d : Direction) :
    Total.resolve m annex .none record d = none ∧
    Total.resolve m annex (.bracket (.terminal [])) record d = none ∧
    Total.resolve m annex (.escape (.terminal [])) record d = none :=
  ⟨rfl,rfl,rfl⟩

def malformed : Slots := ⟨JSString.empty,JSString.empty,.terminal [],false⟩

theorem two_layers :
    Total.matchAt malformed JSString.empty 0 = none ∧
    Total.matchAt RegExpMatcher.leftFirst (lit "bb") 0 = some none ∧
    Total.matchAt RegExpMatcher.leftFirst (lit "ab") 3 = none :=
  ⟨rfl,rfl,rfl⟩

theorem astral_capture :
    Total.matchAt RegExpMatcher.astral (lit "😀𝄞𝄞") 2 =
      some (some ⟨6,[some ⟨2,4⟩]⟩) := by rfl

theorem lookaround :
    Total.matchAt AnnexAudit.exampleSlots AnnexAudit.ab 0 = some none ∧
    Total.matchAt AnnexAudit.behindSlots AnnexAudit.aaa 2 = some (some ⟨3,[some ⟨1,2⟩]⟩) :=
  ⟨rfl,rfl⟩

/-- A v-mode string class can retry a shorter member or its empty
member when the continuation fails. -/
theorem unicode_set_backtracking :
    Total.matchAt RegExpMatcher.withB (lit "ab") 0 = some (some ⟨2,[]⟩) ∧
    Total.matchAt RegExpMatcher.withB (lit "b") 0 = some (some ⟨1,[]⟩) ∧
    Total.matchAt RegExpMatcher.withB (lit "ax") 0 = some none :=
  ⟨rfl,rfl,rfl⟩

theorem longest_string :
    Total.matchAt RegExpMatcher.longest (lit "ab") 0 = some (some ⟨2,[]⟩) ∧
    Total.matchAt RegExpMatcher.longest JSString.empty 0 = some (some ⟨0,[]⟩) :=
  ⟨rfl,rfl⟩

theorem no_missing_result (slots : Slots) (s : JSString) (i : Nat) :
    Total.run slots s i = none ↔ matchAt slots s i = none := by
  conv => rhs; rw [← Total.run_eq]
  simp

theorem no_spurious_match (slots : Slots) (s : JSString) (i : Nat) (result : Option MatchResult) :
    (∃ cert, Total.run slots s i = some cert ∧ cert.val = result) ↔
      matchAt slots s i = some result := by
  conv => rhs; rw [← Total.run_eq]
  exact Option.map_eq_some_iff.symm

end Checks.ExecutableTotal

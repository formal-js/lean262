import Ecma262.Grammar.TokenAudit
import Ecma262.Grammar.Chart.LexicalTotal

namespace Checks.TokenAudit
open Ecma262 Ecma262.Grammar Ecma262.Grammar.TokenAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem conditional (c : Config) (g : Goal) (rest : Source) (n : CodePoint)
    (lo : 48 ≤ n.val) (hi : n.val ≤ 57) :
    Longest c g (63 :: 46 :: n :: rest) [63] (46 :: n :: rest) := by
  rw [longest_iff]
  simp [Ecma262.Grammar.TokenAudit.decimal,lo,hi]

/-- A non-ASCII decimal digit has no DecimalDigit lookahead match. -/
theorem optional (c : Config) (g : Goal) (rest : Source) :
    Longest c g (63 :: 46 :: 0x0660 :: rest) [63,46] (0x0660 :: rest) :=
  longest_iff.mpr ⟨rfl,rfl⟩

theorem dangling (c : Config) (g : Goal) : Longest c g [63,46] [63,46] [] :=
  longest_iff.mpr ⟨rfl,rfl⟩

theorem binding_await (c : Config) :
    ∃ d : Parse c .BindingIdentifier [.on .Await] [⟨[97,119,97,105,116],false,[]⟩],
      ∀ s m j, ExpressionErrors.checkPrimary s m j (root d) ≠ .ok () := by
  obtain ⟨d,h⟩ := direct (k := .BindingIdentifier) (by decide) (c := c)
    (t := ⟨[97,119,97,105,116],false,[]⟩) (p := .Await) (args := [.on .Await])
    (.inr ⟨rfl,rfl⟩) (.inl rfl)
  refine ⟨d,fun s m j yes => ?_⟩
  have := ((h s m j).mp yes).1
  contradiction

theorem escaped_if {c : Config} {t : Token} (esc : 92 ∈ t.text.map Fin.val)
    (sub : Parse c .IdentifierName [] (input t.text))
    (meaning : IdentifierNames.Decodes c (root sub) [105,102]) (k : NT) (role : k ∈ roles)
    (args : List Argument) :
    ∃ d : Parse c k args [t], ∀ s m j, ExpressionErrors.checkPrimary s m j (root d) ≠ .ok () := by
  obtain ⟨d,h⟩ := escaped role args sub esc meaning
  refine ⟨d, fun s m j yes => ?_⟩
  have no := ((h s m j).mp yes).2.1.2.2.2.2 (by decide)
  cases no <;> contradiction

private def check (s : String) (nt : NT := .IdentifierReference) (strict : Bool := false)
    (moduleGoal : Bool := false) (args : List Argument := []) : Option Bool := do
  let t : Token := ⟨s.toList.map (fun c => Fin.ofNat _ c.toNat),false,[]⟩
  let d ← (Chart.totalParse {strict,moduleGoal} nt args [t]).val
  return match ExpressionErrors.checkPrimary strict moduleGoal false (root d) with
    | .ok () => true
    | .error _ => false

#guard check "if" == none
#guard check "i\\u0066" == some false
#guard check "\\u{69}f" == some false
#guard check "as\\u0079nc" == some true
#guard check "async" == some true
#guard check "enum" == none
#guard check "await" .LabelIdentifier false true == some false
#guard check "await" .IdentifierReference false false [.on .Await] == none
#guard check "await" .BindingIdentifier false false [.on .Await] == some false
#guard check "awa\\u0069t" .BindingIdentifier false false [.on .Await] == some false
#guard check "awa\\u0069t" .BindingIdentifier == some true
#guard check "yie\\u006Cd" .LabelIdentifier true == some false
#guard check "stati\\u0063" .IdentifierReference true == some false
#guard check "stati\\u0063" .IdentifierReference false == some true
#guard check "ev\\u0061l" .BindingIdentifier true == some false
#guard check "ev\\u0061l" .IdentifierReference true == some true

end Checks.TokenAudit

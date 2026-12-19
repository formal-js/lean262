module

public import Ecma262.Grammar.Chart.StringToken
public import Ecma262.Grammar.Chart.SingleExpression.Lexer

@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression

/-- The syntactic token rule asks for a lexical derivation over the
entire text in its own environment. A prefix, even a maximal one,
does not satisfy that demand. All misses keep the generic chart query. -/
def derive (c : Config) (ρ : Env) : (args : List Argument) →
    (nt : NT) → (src : Source) → Option (D c ρ [.call nt args] (input src) [])
  | [], .RegularExpressionLiteral, p :: xs => do
    if lead : p = 47 then
      let seg ← Lexer.scan c xs
      if last : seg.rest = [] then
        have eq : p :: xs = 47 :: seg.chunk := by simpa [lead,last] using seg.split
        have full : D c ρ [.call .RegularExpressionLiteral []] (input (47::seg.chunk)) [] := by
          rw [←List.append_nil (input _)]
          exact seg.read .done
        eq.symm ▸ some full
      else none
    else none
  | args, nt, src => StringToken.derive c ρ args nt src

theorem only {c : Config} {ρ : Env} {args : List Argument} {nt : NT} {src : Source}
    {d : D c ρ [.call nt args] (input src) []}
    (hit : derive c ρ args nt src = some d) :
    (args = [] ∧ nt = .RegularExpressionLiteral) ∨
      StringToken.derive c ρ args nt src = some d := by
  unfold derive at hit
  split at hit
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr hit

end Ecma262.Grammar.Chart.SingleExpression

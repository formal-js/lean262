import Checks.StringToken
import Ecma262.Runtime.SourceAgreement.Localization.Regexp

namespace Ecma262.Checks.RegexpReplay
open Grammar Chart Runtime.SourceAgreement.Localization

variable {c : Config} {ρ : Env} {args : List Argument} {nt : NT} {src : Source}

/-- The replayed token has the same entire lexical forest as every
successful general query for this text, for any enclosing environment. -/
theorem identical (d e : D c ρ [.call nt args] (input src) [])
    (hit : SingleExpression.derive c ρ args nt src = some d) : d.forest = e.forest := by
  rcases SingleExpression.only hit with ⟨rfl,rfl⟩ | old
  · have view {ts : Stream} (p : D c ρ [.call .RegularExpressionLiteral []] ts []) :
        ∃ xs, Lexical.Piece c .RegularExpressionLiteral ts xs ∧
          p.forest = [Lexical.node .RegularExpressionLiteral ts xs] := by
      cases p with
      | call mem enabled sub check done =>
        cases done
        refine ⟨sub.forest,?_,by simp [Derivation.forest,Lexical.node]; rfl⟩
        simpa only [List.append_nil] using
          (show Lexical.Piece c .RegularExpressionLiteral _ sub.forest from
            ⟨_,_,mem,enabled,check,sub,rfl⟩)
    obtain ⟨_,p,a⟩ := view d
    obtain ⟨_,q,b⟩ := view e
    rw [a,b,Lexical.Regexp.literal c p q]
  · exact StringToken.identical d e old

private def quick (s : String) : Bool :=
  let src : Source := s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩
  (SingleExpression.derive {} (fun _ => true) [] .RegularExpressionLiteral src).isSome

#guard quick "/a/"
#guard quick "/[a-z]+/giu"
#guard quick "/[\\]/]/u"
#guard quick "/a\\\\b\\/c/g"
#guard quick "/[/]/"
-- Flags and patterns are checked for early errors separately.
#guard quick "/a/gg"
#guard quick "/(/"
#guard !(quick "/a/;")
#guard !(quick "/a/\n")
#guard !(quick "/a/g ")
#guard !(quick "/a//b/")
#guard !(quick "//")
#guard !(quick "/*x*/")
#guard !(quick "/[x/")
#guard !(quick "/a\n/")
#guard !(quick "x/a/")
#guard !(quick "")
end Ecma262.Checks.RegexpReplay

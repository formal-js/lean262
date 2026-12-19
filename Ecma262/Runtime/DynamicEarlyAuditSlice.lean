module

public import Ecma262.Runtime.DynamicEarlyAuditContext
public import Ecma262.Runtime.DynamicEarlyAuditExtend

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode LexicalDeterminism
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- Data for projecting the expression's ASI decisions onto a fragment.
The final semicolon, if present, moves from immediately before a real
closing token to an insertion at the fragment's end of input. -/
structure Slice (c : Config) (outer goal : NT) (args : List Argument)
    (front whole : Grammar.Stream) (w : Token) extends Context c outer goal args front whole where
  syn : LexicalAudit.syntactic goal = true
  pair : Balance.Pair
  word : w.text.map Fin.val = [pair.right]
  endPath : ∀ {pre}, Parse c goal args pre → ∀ rest, allowed c outer [] (front ++ pre) w rest

namespace RawShape
variable {k : DynamicKind} (s : RawShape c k out xs)

def paramsSlice : Slice c k.expressionGoal .FormalParameters k.parameterFlags s.paramFront s.params s.right :=
  ⟨s.param_context,rfl,.paren,s.rightWord,fun p => s.allowed_right p⟩

def bodySlice : Slice c k.expressionGoal k.bodyGoal k.bodyFlags s.bodyFront s.body s.closeBrace :=
  ⟨s.body_context,by cases k <;> rfl,.brace,s.closeWord,fun p rest => by
    simpa only [bodyFront,paramFront,List.append_assoc,List.cons_append,List.nil_append]
      using s.allowed_close p rest⟩

end RawShape

namespace Slice
variable {outer goal : NT} {args : List Argument} {front whole pre : Grammar.Stream}
    (s : Slice c outer goal args front whole w)
include s

theorem stable (t : Token) (xs ys : Grammar.Stream) : Stable t xs (xs ++ w :: ys) := by
  cases xs with
  | cons => exact stable_cons _ _ _ _
  | nil =>
    intro pair
    apply Bool.eq_iff_iff.mpr
    have ne : w.text.map Fin.val ≠ pair.second := by
      rw [s.word]
      cases s.pair <;> cases pair <;> decide
    simp [Pair.match_iff,ne]

theorem keep (inside : pre <+: whole)
    (h : ¬mandatory c outer [] (front ++ pre) t (xs ++ w :: ys)) :
    ¬mandatory c goal args pre t xs := by
  rintro ⟨line,restricted,role,path,possible⟩
  exact h ((s.toContext.force inside).mpr ⟨line,restriction_transport s.syn restricted
    (s.stable t xs ys),role,token_transport s.syn path (stable_semi _ _),possible⟩)

theorem insert (inside : pre <+: whole)
    (h : BeforeToken c outer [] (front ++ pre) t (xs ++ w :: ys) role) :
    BeforeToken c goal args pre t xs role := by
  cases s.toContext.site inside h with
  | offending bad ok kept =>
    exact .offending (fun a => bad (allow_transport s.syn a (s.stable t xs ys))) ok kept
  | restricted a ok => exact .restricted (restriction_transport s.syn a (s.stable t xs ys).symm) ok

theorem final (inside : pre <+: whole)
    (h : BeforeToken c outer [] (front ++ pre) w ys role) :
    Steps c goal args pre [] [semi] [true] [role] := by
  apply Steps.eof
  · rintro ⟨p⟩
    cases h with
    | offending bad => exact bad (s.endPath p ys)
    | restricted hit =>
      exact (Balance.parse s.pair s.syn p).not_restricted s.syn s.word
        ((s.toContext.restricted inside).mp hit)
  · simp only [insertSemicolon,Bool.and_eq_true,bne_iff_ne]
    exact ⟨h.permitted,trivial⟩

end Slice
end Ecma262.Runtime.DynamicEarlyAudit

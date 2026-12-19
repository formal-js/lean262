module

public import Ecma262.Runtime.DynamicEarlyAuditJoined

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Joined
open Grammar ASI LexBoundary

variable {c : Config} {g : NT} {prev original pre post : Grammar.Stream}
    {joined rest : Source} {gs : List (Bool × Bool)} {ms : List Bool} {t : Token}

/-- Cut immediately before the false bit of a designated original token.
If it carries an insertion, the true bit belongs to the prefix and the
augmented prefix ends in a virtual semicolon. This does not require a
syntactic parse or an assumption that the ASI steps are complete. -/
theorem prefix_mask (lex : Lexed c g args prev first pending gs source original ms)
    (eq : original = pre ++ t :: post) :
    ∃ out bits more, Cuts.Mask out bits ∧ written bits out = pre ∧ ms = bits ++ false :: more := by
  induction lex generalizing pre with
  | eof => simp at eq
  | discard _ _ _ _ ih => exact ih eq
  | @emit i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    cases pre with
    | nil =>
      cases i with
      | false => exact ⟨[],[],_,.nil,rfl,rfl⟩
      | true => exact ⟨[semi],[true],_,.last,rfl,rfl⟩
    | cons x pre =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨out,bits,more,mask,rfl,rfl⟩ := ih tail
      cases i with
      | false => exact ⟨_ :: out,false :: bits,more,.copy mask,rfl,rfl⟩
      | true => exact ⟨semi :: _ :: out,true :: false :: bits,more,.insert mask,rfl,rfl⟩

private theorem identity (c : Config) (g : NT) (ts : Grammar.Stream) :
    Context c g g [] [] ts :=
  ⟨rfl,fun h => h,fun _ _ h => h⟩

/-- The scanner may be stopped at the *source* boundary of the joined
parameters with its current syntactic goal and prefix unchanged. It does
not matter where the enclosing parse puts the end of FormalParameters. -/
theorem project (ends : Ends c joined (10 :: 41 :: rest))
    (lex : Lexed c g [] prev false [] gs (joined ++ (10 :: 41 :: rest)) original ms) :
    ∃ pre t post bits more hs, original = pre ++ t :: post ∧
      t.text.map Fin.val = [41] ∧ rawTokens pre ++ t.leading = joined ++ [10] ∧
      ms = bits ++ false :: more ∧ Lexed c g [] prev false [] hs joined pre bits := by
  obtain ⟨pre,t,post,eq,text,layout,_,_,resume⟩ := split ends lex
  obtain ⟨out,bits,more,mask,writtenEq,bitsEq⟩ := prefix_mask lex eq
  obtain ⟨_,_,_,_,_,_,_,_,lead,_,_,_,_,leading,_⟩ := resume
  have layout' : [] ++ joined = rawTokens (written bits out) ++ lead := by
    rw [writtenEq]
    rw [leading,←List.append_assoc] at layout
    exact (List.append_cancel_right layout).symm
  have scan := lex
  rw [eq,←writtenEq,bitsEq] at scan
  obtain ⟨hs,result⟩ := project_lex (identity c g (prev ++ out)) (by rfl)
    ends mask rfl layout' (by rw [leading]; exact List.prefix_append ..) scan
  rw [writtenEq] at result
  exact ⟨pre,t,post,bits,more,hs,eq,text,layout,bitsEq,result⟩

end Ecma262.Runtime.DynamicEarlyAudit.Joined

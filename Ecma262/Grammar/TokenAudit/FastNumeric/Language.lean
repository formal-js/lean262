module

public import Ecma262.Grammar.TokenAudit.Common
public import Ecma262.Grammar.TriviaAudit.Goals
public import Ecma262.Grammar.JSONScript.Number

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastNumeric
open JSONScript.Numeric
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {c : Config} {g : Goal} {src rest : Source} {p : CodePoint}

private def others := TriviaAudit.nonHash.filter (fun nt => !reachable.contains nt) ++
  [.PrivateIdentifier,.HashbangComment]

def digits : List CodePoint := [48,49,50,51,52,53,54,55,56,57]

private theorem closedDigit (c : Config) : digits.all (ParseFailure.Closed c others) := by
  rcases c with ⟨_|_,_|_,_⟩ <;> rfl

theorem keep (digit : p ∈ digits) : ¬trivia c (p::src) rest := by
  have cl := List.all_eq_true.mp (closedDigit c) p digit
  rintro (h|h|h|h|h) <;> exact ParseFailure.Closed.noLexical cl (by decide) h

theorem only (digit : p ∈ digits) :
    lexical c g.nt (p::src) rest ↔ lexical c .NumericLiteral (p::src) rest := by
  rw [token_iff (keep digit)]
  constructor
  · rintro ⟨nt,m,h⟩
    have check : (common ++ extra g).all (fun k => k == .NumericLiteral || others.contains k) := by
      cases g <;> rfl
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check _ m) with yes|no
    · cases beq_iff_eq.mp yes; exact h
    · have cl := List.all_eq_true.mp (closedDigit c) p digit
      exact False.elim (ParseFailure.Closed.noLexical cl (List.contains_iff_mem.mp no) h)
  · exact fun h => ⟨_,List.mem_append.mpr (.inl (by decide)),h⟩

/-- The numeric grammar has no lookahead atoms. Attach an arbitrary
continuation to a match, retaining each production and its local check. -/
theorem append (d : Derivation c (productions c) env atoms start finish)
    (good : atoms.all permitted) (suffix : Stream) :
    Nonempty (Derivation c (productions c) env atoms (start ++ suffix) (finish ++ suffix)) := by
  induction d with
  | done => exact ⟨.done⟩
  | word | char | noLT | look | token => simp [permitted] at good
  | skip _ ih =>
    obtain ⟨more⟩ := ih (Bool.and_eq_true_iff.mp good).2
    exact ⟨.skip more⟩
  | take _ ih =>
    obtain ⟨more⟩ := ih good
    exact ⟨.take more⟩
  | chars text _ ih =>
    obtain ⟨more⟩ := ih (Bool.and_eq_true_iff.mp good).2
    rw [List.append_assoc]
    exact ⟨.chars text more⟩
  | call rule active _ check _ sub next =>
    simp only [List.all_cons,Bool.and_eq_true,permitted] at good
    obtain ⟨one⟩ := sub (List.all_eq_true.mp (closed c _ good.1) _ rule)
    obtain ⟨two⟩ := next good.2
    rw [List.append_assoc] at one ⊢
    exact ⟨.call rule active one check two⟩

theorem extend (read : lexical c .NumericLiteral src []) (rest : Source) :
    lexical c .NumericLiteral (src ++ rest) rest := by
  obtain ⟨d⟩ := read
  simpa only [lexical,Derives,input,List.map_append,List.map_nil,List.nil_append] using
    append d (by decide) (input rest)

theorem maximal (chunk : Source) (barrier : allowed p.val = false)
    (other : Source) (lex : lexical c .NumericLiteral (chunk ++ p :: rest) other) :
    (p :: rest).length ≤ other.length := by
  obtain ⟨d⟩ := lex
  obtain ⟨ds,spell,good⟩ := safe d (by decide)
  rw [StringNumeric.spell_input,StringNumeric.spell_input,List.map_append] at spell
  rcases List.append_eq_append_iff.mp spell with ⟨more,eq,suffix⟩ | ⟨more,eq,suffix⟩
  · cases more with
    | nil => simpa using Nat.le_of_eq (congrArg List.length suffix)
    | cons x xs =>
      have hd := (List.cons.inj suffix).1
      have bad : allowed p.val = true := List.all_eq_true.mp good _ (by simp [eq,hd])
      simp [barrier] at bad
  · have h := congrArg List.length suffix
    simp only [List.length_map,List.length_append] at h
    omega

end Ecma262.Grammar.TokenAudit.FastNumeric

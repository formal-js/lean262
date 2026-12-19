module

public import Ecma262.Runtime.DynamicEarlyAuditCutsMask

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts
open Grammar ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {g : NT} {args : List Argument} {prev pre ts : Grammar.Stream}
    {source pending : Source} {t : Token} {pm ms : List Bool}

/-- The state just before token emission, including every discarded
input element as pending trivia. The same goal sequence minus its
head witnesses the residual scan immediately after emission. -/
private theorem front {ins : Bool}
    (lex : Lexed c g args prev false pending gs source (t :: ts) (emitMask ins ++ ms)) :
    t.lineBefore = containsLT t.leading ∧
    ∃ rt rem after, pending ++ source = t.leading ++ (t.text ++ after) ∧
      Lexed c g args prev false t.leading (rt :: rem) (t.text ++ after)
        (t :: ts) (emitMask ins ++ ms) ∧
      Lexed c g args (prev ++ emitTokens ins t) false [] rem after ts ms := by
  generalize e : t :: ts = actual at lex
  generalize m : emitMask ins ++ ms = bits at lex
  generalize f : false = first at lex
  induction lex with
  | eof => contradiction
  | discard _ step _ _ ih =>
    cases f
    obtain ⟨flag,rt,rem,after,eq,resume,more⟩ := ih e m rfl
    exact ⟨flag,rt,rem,after,by rw [step.parts,←List.append_assoc,eq],resume,more⟩
  | @emit inserted _ _ r tail _ _ _ _ _ _ _ ctx probe step keep more =>
    cases e
    have same : ins = inserted := by
      cases ins <;> cases inserted <;> first | rfl | simp [emitMask] at m
    subst inserted
    have eq := List.append_cancel_left m
    cases eq
    cases f
    refine ⟨rfl,(r,tail),_,_,congrArg (_ ++ ·) step.parts,?_,more⟩
    rw [←step.parts]
    exact .emit ctx probe step keep more

def inserted (bs : List Bool) : Bool := bs.getLast?.getD false

private theorem inserted_copy (bs : List Bool) : inserted (false :: bs) = inserted bs := by
  cases bs <;> rfl

private theorem inserted_pair (bs : List Bool) : inserted (true :: false :: bs) = inserted bs := by
  cases bs <;> rfl

/-- The exact transition at an observed delimiter. The pre-emission
prefix `past` excludes a possible virtual semicolon and `before` includes
it. The pre-emission scanner still carries the lookahead obligation for
that insertion. -/
structure At (c : Config) (g : NT) (args : List Argument)
    (before : Grammar.Stream) (ins : Bool) (t : Token) (ts : Grammar.Stream)
    (ms : List Bool) : Prop where
  line : t.lineBefore = containsLT t.leading
  scans : ∃ past rt rem, before = whenInserted ins past ∧
    Lexed c g args past false t.leading (rt :: rem) (t.text ++ rawTokens ts)
      (t :: ts) (emitMask ins ++ ms) ∧
    Lexed c g args (before ++ [t]) false [] rem (rawTokens ts) ts ms

private theorem now {ins : Bool}
    (lex : Lexed c g args prev false [] gs (rawTokens (t :: ts)) (t :: ts) (emitMask ins ++ ms)) :
    At c g args (whenInserted ins prev) ins t ts ms := by
  obtain ⟨line,rt,rem,after,eq,resume,more⟩ := front lex
  have same : rawTokens ts = after := by
    simp only [List.nil_append,rawTokens,List.flatMap_cons,List.append_assoc] at eq
    exact List.append_cancel_left (List.append_cancel_left eq)
  subst after
  refine ⟨line,prev,rt,rem,rfl,resume,?_⟩
  cases ins
  · exact more
  · simp only [whenInserted,↓reduceIte,List.append_assoc,List.singleton_append];exact more

private theorem pass {ins : Bool}
    (lex : Lexed c g args prev false [] gs (rawTokens (t :: ts)) (t :: ts) (emitMask ins ++ ms)) :
    ∃ rem, Lexed c g args (prev ++ emitTokens ins t) false [] rem (rawTokens ts) ts ms := by
  obtain ⟨_,_,rem,after,eq,_,more⟩ := front lex
  have same : rawTokens ts = after := by
    simp only [List.nil_append,rawTokens,List.flatMap_cons,List.append_assoc] at eq
    exact List.append_cancel_left (List.append_cancel_left eq)
  exact ⟨rem,same.symm ▸ more⟩

theorem at_token (lex : Lexed c g args prev false [] gs source
    (written pm pre ++ t :: ts) (pm ++ false :: ms))
    (ok : Mask pre pm)
    (full : source = rawTokens (written pm pre ++ t :: ts)) :
    At c g args (prev ++ pre) (inserted pm) t ts ms := by
  subst source
  induction ok generalizing prev gs with
  | nil =>
    rw [List.append_nil]
    exact now (ins := false) lex
  | last => exact now (ins := true) lex
  | copy _ ih =>
    simp only [written,List.cons_append] at lex
    obtain ⟨_,more⟩ := pass (ins := false) lex
    rw [inserted_copy]
    simpa only [emitTokens,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.singleton_append]
      using ih more
  | insert _ ih =>
    simp only [written,List.cons_append] at lex
    obtain ⟨_,more⟩ := pass (ins := true) lex
    rw [inserted_pair]
    simpa only [emitTokens,↓reduceIte,List.append_assoc,List.cons_append,List.nil_append]
      using ih more

end Ecma262.Runtime.DynamicEarlyAudit.Cuts

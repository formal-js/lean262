module

public import Ecma262.Runtime.DynamicEarlyAuditShorten
public import Ecma262.Runtime.DynamicEarlyAuditLexEnd
public import Ecma262.Runtime.DynamicEarlyAuditCutsMask

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- All input elements beginning within the fragment end there. The
condition includes probes made under the goal before insertion. -/
def Ends (c : Config) (src tail : Source) : Prop :=
  ∀ a b, src = a ++ b → b ≠ [] → Contained c b tail

theorem Ends.body (c : Config) (xs : Source) : Ends c (xs ++ [10]) [125] := by
  intro a b eq ne
  rcases List.append_eq_append_iff.mp eq with ⟨more,_,e⟩|⟨more,_,rfl⟩
  · cases more with
    | nil => cases e; exact contained_of_no_final (fun g => LexEnd.no_final c g [])
    | cons x more =>
      obtain ⟨_,h⟩ := List.cons.inj e
      exact (ne (List.append_eq_nil_iff.mp h.symm).2).elim
  · exact contained_of_no_final fun g => by simpa using LexEnd.no_final c g more

theorem Ends.drop (h : Ends c (chunk ++ rest) tail) : Ends c rest tail := by
  rintro a b rfl ne
  exact h (chunk ++ a) b (List.append_assoc ..).symm ne

private theorem current (scan : Scan c first pending gs full (t :: tokens)) :
    pending <+: t.leading ∧ t.text ≠ [] := by
  generalize eq : t :: tokens = all at scan
  induction scan with
  | endOfInput => contradiction
  | emit step _ _ _ => cases eq; exact ⟨List.prefix_refl _,step.nonempty⟩
  | discard _ _ _ ih =>
    have p := ih eq
    exact ⟨List.IsPrefix.trans (List.prefix_append ..) p.1,p.2⟩

private theorem empty (scan : Scan c false pending gs full (original ++ w :: more))
    (eq : pending ++ ([] : Source) = rawTokens original ++ trailing) :
    original = [] := by
  cases original with
  | nil => rfl
  | cons t tokens =>
    have a := current (t := t) scan
    have le := a.1.length_le
    have pos := List.length_pos_iff.mpr a.2
    have size := congrArg List.length eq
    simp only [rawTokens,List.flatMap_cons,List.length_append,List.length_nil] at size
    omega

private theorem emitted (lead : trailing <+: pending)
    (eq : pending ++ src = rawTokens [] ++ trailing) : src = [] := by
  have le := lead.length_le
  have size := congrArg List.length eq
  simp only [rawTokens,List.flatMap_nil,List.length_append,List.length_nil] at size
  exact List.length_eq_zero_iff.mp (by omega)

private theorem no_more
    (marks : Cuts.Mask ts bits) (eq : written bits ts = []) :
    bits = [] ∨ bits = [true] := by
  cases marks with
  | nil => exact .inl rfl
  | last => exact .inr rfl
  | copy | insert => contradiction

private theorem next_token (marks : Cuts.Mask ts bits)
    (eq : written bits ts = t :: tokens) (bitsEq : bits ++ false :: ms = emitMask i ++ rest) :
    ∃ tail bs, Cuts.Mask tail bs ∧ ts = emitTokens i t ++ tail ∧
      bits = emitMask i ++ bs ∧ rest = bs ++ false :: ms ∧ written bs tail = tokens := by
  cases marks with
  | nil | last => contradiction
  | copy h =>
    cases i <;> cases bitsEq
    cases eq
    exact ⟨_,_,h,rfl,rfl,rfl,rfl⟩
  | insert h =>
    cases i <;> cases bitsEq
    cases eq
    exact ⟨_,_,h,rfl,rfl,rfl,rfl⟩

/-- Project the scan up to the delimiter. The outer scanner may still
have arbitrary tokens to emit. Any insertion just before the closing
token becomes the fragment's optional EOF mark. -/
theorem project_lex {goal : NT} {w : Token} (ctx : Context c outer goal args front whole)
    (safe : Safe tail) (ends : Ends c src tail)
    (mask : Cuts.Mask ts bits) (eq : whole = pre ++ ts)
    (layout : pending ++ src = rawTokens (written bits ts) ++ trailing)
    (lead : trailing <+: w.leading)
    (lex : Lexed c outer [] (front ++ pre) false pending gs (src ++ tail)
      (written bits ts ++ w :: more) (bits ++ false :: ms)) :
    ∃ hs, Lexed c goal args pre false pending hs src (written bits ts) bits := by
  generalize pos : front ++ pre = before at lex
  generalize inputEq : src ++ tail = full at lex
  generalize tokensEq : written bits ts ++ w :: more = tokens at lex
  generalize marksEq : bits ++ false :: ms = marks at lex
  generalize firstEq : false = first at lex
  induction lex generalizing pre ts bits src with
  | eof =>
    simp at tokensEq
  | discard context step skip next ih =>
    subst firstEq pos inputEq tokensEq marksEq
    by_cases done : src = []
    · subst src
      have last := empty (Scan.discard step skip next.scan) layout
      rw [last]
      exact ⟨[],.eof (no_more mask last)⟩
    have inside : pre <+: whole := ⟨_,eq.symm⟩
    obtain ⟨rest,rfl⟩ := ends [] src rfl done step
    have short := shorten safe step
    rw [short.parts] at ends layout
    rw [←List.append_assoc] at layout
    obtain ⟨hs,sub⟩ := ih ends.drop mask eq layout rfl rfl rfl rfl rfl
    exact ⟨_,.discard ((ctx.lexical inside).mp context) short ((trivia_iff safe).mp skip) sub⟩
  | @emit i _ _ _ _ _ _ _ _ _ _ _ context probeOld step keep next ih =>
    subst firstEq pos inputEq
    have inside : pre <+: whole := ⟨_,eq.symm⟩
    cases writtenEq : written bits ts with
    | nil =>
      rw [writtenEq] at tokensEq layout
      cases tokensEq
      have zero := emitted lead layout
      subst src
      exact ⟨[],.eof (no_more mask writtenEq)⟩
    | cons t original =>
      rw [writtenEq,List.cons_append] at tokensEq
      cases tokensEq
      obtain ⟨restTs,bs,piece,tokenEq,bitsEq,rfl,outEq⟩ := next_token mask writtenEq marksEq
      rw [writtenEq] at layout
      simp only [rawTokens,List.flatMap_cons,List.append_assoc] at layout
      have e := List.append_cancel_left layout
      have ne : src ≠ [] := by
        rw [e]
        exact fun h => step.nonempty (List.append_eq_nil_iff.mp h).1
      have contained : Contained c src tail := ends [] src rfl ne
      obtain ⟨rest,rfl⟩ := contained step
      have short := shorten safe step
      have rem := List.append_cancel_left (short.parts.symm.trans e)
      have newEq := eq.trans (congrArg (pre ++ ·) tokenEq)
      rw [←List.append_assoc] at newEq
      have pos' : whenInserted i pre <+: whole := by
        cases i
        · exact inside
        · exact ⟨_ :: restTs,by rw [newEq]; simp [whenInserted,emitTokens]; rfl⟩
      rw [short.parts] at ends
      have nextLayout : [] ++ rest = rawTokens (written bs restTs) ++ trailing := by
        rw [outEq]; exact rem
      obtain ⟨_,sub⟩ := ih ends.drop piece newEq nextLayout (List.append_assoc ..).symm rfl
        (by rw [outEq]) rfl rfl
      rw [outEq] at sub
      rw [bitsEq]
      refine ⟨_,.emit ((ctx.lexical pos').mp ?_) (fun h => probe safe contained
        (ctx.probe inside (probeOld h))) short (mt (trivia_iff safe).mpr keep) sub⟩
      cases i <;> simpa [whenInserted] using context

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary

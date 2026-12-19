module

public import Ecma262.Runtime.DynamicEarlyAuditSlash
public import Ecma262.Runtime.DynamicEarlyAuditForward

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Compare
open Grammar ASI LexicalDeterminism
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem depth (h : Completes c .FormalParameters args pre [] bs) :
    Balance.sum .paren pre = 0 := by
  obtain ⟨_,_,steps,_,⟨p⟩⟩ := h
  have total := (Balance.parameters .paren p).total
  rw [Balance.append] at total
  cases steps <;> change Balance.sum .paren pre + 0 = 0 at total <;> simpa using total

theorem no_close (h : Completes c .FormalParameters args pre [] bs)
    (d : Completes c .FormalParameters args pre (t :: xs) ms)
    (close : t.text.map Fin.val = [41]) : False := by
  obtain ⟨_,_,steps,_,⟨p⟩⟩ := d
  have bound := (Balance.parameters .paren p).prefix
  cases steps with
  | @copy _ _ _ out _ _ _ _ _ =>
    have bad := bound (pre ++ [t]) out (by simp)
    rw [Balance.append,depth h,Balance.cons,close] at bad
    exact (by decide : ¬ ((0 : Int) ≤ -1)) bad
  | @insert _ _ _ _ out _ _ _ _ _ =>
    have bad := bound (pre ++ [semi,t]) out (by simp)
    rw [Balance.append,depth h,Balance.cons,Balance.cons,close] at bad
    exact (by decide : ¬ ((0 : Int) ≤ -1)) bad

theorem Frame.emit (f : Frame c args whole pre (x :: ys) ns)
    (eq : ns ++ false :: later = emitMask i ++ after) :
    ∃ bs, ns = emitMask i ++ bs ∧ after = bs ++ false :: later ∧
      (whenInserted i pre <+: whole) ∧
      Frame c args whole (pre ++ emitTokens i x) ys bs := by
  obtain ⟨ts,full,mask,src⟩ := f.extent
  cases mask with
  | nil | last => contradiction
  | @copy rest bs t below =>
    cases src
    cases i with
    | false =>
      cases eq
      exact ⟨bs,rfl,rfl,f.inside,f.complete.next,rest,by simp [full,emitTokens],below,rfl⟩
    | true => simp [emitMask] at eq
  | @insert rest bs t below =>
    cases src
    cases i with
    | false => simp [emitMask] at eq
    | true =>
      cases eq
      exact ⟨bs,rfl,rfl,⟨x :: rest,by simp [full,whenInserted]⟩,f.complete.next,rest,
        by simp [full,emitTokens],below,rfl⟩

theorem slashes (c : Config) (args : List Argument) : SlashRule c args := by
  intro pending gs xs tokens part scan
  obtain ⟨_,_,_,_,steps,⟨p⟩⟩ := part
  cases scan with
  | discard _ skip _ => exact ⟨_,skip⟩
  | emit step keep rest => exact (Slash.forced rfl rest p steps step keep).elim

private theorem final_token (long : Scan c false pending gs (10 :: 41 :: more) (ys ++ w :: after))
    (frame : Frame c args whole pre ys ns)
    (done : Completes c .FormalParameters args pre [] bs) :
    ys = [] ∧ ns = bs ∧ rawTokens ys ++ w.leading = pending ++ ([] ++ [10]) := by
  obtain ⟨t,tail,eq,word,lead⟩ := atEnd long
  cases ys with
  | nil =>
    cases eq
    exact ⟨rfl,frame.complete.eof done,lead⟩
  | cons y ys =>
    cases eq
    exact (no_close done frame.complete word).elim

private theorem at_close (word : chunk.map Fin.val = [41])
    (parts : src ++ 10 :: 41 :: more = chunk ++ rest)
    (step : Longest c g src text remain) : text.map Fin.val = [41] := by
  cases chunk with
  | nil => contradiction
  | cons p ps =>
    cases src with
    | nil => exact (Nat.not_lt_zero _ (ParseFailure.shorter step)).elim
    | cons a src =>
      have h : a = (41 : CodePoint) := Fin.ext (by rw [(List.cons.inj parts).1]; exact (List.cons.inj word).1)
      subst a
      obtain ⟨rfl,_⟩ := step.unique (Joined.close c g src)
      rfl

/-- The token stream and ASI mask up through the end of the separate
parameter parse appear unchanged in the whole expression. Pending
trivia at EOF goes onto the right parenthesis along with the extra LF. -/
theorem follow (s : Slice c outer .FormalParameters args front whole w)
    (word : w.text.map Fin.val = [41])
    (short : Lexed c .FormalParameters args pre false pending gs src xs ms)
    (part : Part c args xs)
    (done : Completes c .FormalParameters args pre xs ms)
    (frame : Frame c args whole pre ys ns)
    (long : Lexed c outer [] (front ++ pre) false pending hs (src ++ 10 :: 41 :: more)
      (ys ++ w :: after) (ns ++ false :: later)) :
    ys = xs ∧ ns = ms ∧ rawTokens ys ++ w.leading = pending ++ (src ++ [10]) := by
  generalize f : false = first at short
  induction short generalizing ys ns hs with
  | eof => exact final_token long.scan frame done
  | @discard _ _ _ _ _ src _ _ _ _ _ _ step skip next ih =>
    subst f
    have big := part.forward (slashes c args) (.discard step skip next.scan) more step
    have skipBig := (LexBoundary.trivia_iff (LexBoundary.safe_lf (41 :: more))).mpr skip
    generalize fullEq : _ ++ 10 :: 41 :: more = all at long big skipBig
    generalize tokensEq : ys ++ w :: after = allTokens at long
    generalize bitsEq : ns ++ false :: later = allMarks at long
    cases long with
    | eof => simp at tokensEq
    | emit _ _ other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees big other skipBig
      exact (keep skipBig).elim
    | discard _ other _ sub =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees big other skipBig
      subst allTokens allMarks
      simp only [step.parts,List.append_assoc]
      simpa only [List.append_assoc] using ih part done frame sub rfl
  | @emit j before _ _ _ _ _ _ _ _ _ _ ctx probe step keep next ih =>
    subst f
    have forward : Forward c _ more := part.forward (slashes c args)
      (.emit step keep next.scan) more
    have big := forward step
    have keepBig := mt (LexBoundary.trivia_iff (LexBoundary.safe_lf (41 :: more))).mp keep
    generalize fullEq : _ ++ 10 :: 41 :: more = all at long big keepBig
    generalize tokensEq : ys ++ w :: after = allTokens at long
    generalize bitsEq : ns ++ false :: later = allMarks at long
    cases long with
    | eof => simp at tokensEq
    | discard _ other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other big skip
      exact (keepBig skip).elim
    | @emit i _ _ r tail _ _ _ _ _ _ _ context old other _ sub =>
      subst all
      cases ys with
      | nil =>
        cases tokensEq
        exact (no_close frame.complete done (at_close word other.parts step)).elim
      | cons y ys =>
        cases tokensEq
        obtain ⟨bits,rfl,rfl,inside,frame'⟩ := frame.emit bitsEq
        have place : lexicalContext c .FormalParameters args (whenInserted i before) false r tail := by
          apply (s.toContext.lexical inside).mp
          cases i <;> simpa [whenInserted] using context
        by_cases same : i = j
        · subst j
          rw [place.unique ctx] at other
          obtain ⟨rfl,rfl⟩ := big.unique other
          rw [List.append_assoc] at sub
          obtain ⟨rfl,rfl,layout⟩ := ih part.tail (done.next (i := i)) frame' sub rfl
          refine ⟨rfl,rfl,?_⟩
          simp only [rawTokens,List.flatMap_cons,List.append_assoc,step.parts] at layout ⊢
          rw [layout,List.nil_append]
        · cases i <;> cases j <;> try contradiction
          · refine (opposite place other frame.complete (forward.probe (probe rfl)) done ?_).elim
            rintro rfl
            have e := List.append_cancel_left (big.parts.symm.trans other.parts)
            subst e
            exact (s.stable _ _ _).trans (observed (slashes c args) next.scan part.tail sub.scan _).symm
          · refine (opposite ctx big done (s.toContext.probe frame.inside (old rfl))
              frame.complete ?_).elim
            rintro rfl
            have e := List.append_cancel_left (big.parts.symm.trans other.parts)
            subst e
            exact (observed (slashes c args) next.scan part.tail sub.scan _).trans (s.stable _ _ _).symm

end Ecma262.Runtime.DynamicEarlyAudit.Compare

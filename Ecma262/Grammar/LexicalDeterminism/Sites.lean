module

public import Ecma262.Grammar.LexicalDeterminism.Fallback

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

/-- An unprotected two-word test, or a direct invocation of the one
nonterminal whose first symbol can be such a test. -/
def sensitiveAtom : Atom → Bool
  | .call .ExpressionStatement _ => true
  | .opt a => sensitiveAtom a
  | a => !single a

private def clear (body : List Atom) : Bool := body.all fun a => !sensitiveAtom a

private def header : List Atom → Bool
  | .word [102,111,114] :: .word [40] :: _ :: tail => clear tail
  | _ => false

private def awaitHeader : List Atom → Bool
  | .word [102,111,114] :: .word [97,119,97,105,116] :: .word [40] :: _ :: tail => clear tail
  | _ => false

private def shape (nt : NT) (r : Rule) : Bool :=
  clear r.rhs ||
    (((nt == .ExpressionStatement || nt == .Statement) && clear r.rhs.tail) ||
    (((nt == .ForStatement || nt == .ForInOfStatement) && header r.rhs) ||
    (nt == .ForInOfStatement && r.conditions.contains (.Await,true) && awaitHeader r.rhs)))

private def verified (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      let nt := NT.ofNat i
      (productions c nt).all (shape nt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem verify (c : Config) : verified c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem shape_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    shape nt r = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp (verify c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  exact List.all_eq_true.mp checks _ member

def Consumed (a : Atom) (part : Stream) : Prop :=
  match a with
  | .word text => ∃ t : Token, part = [t] ∧ t.text.map Fin.val = text
  | _ => True

theorem consumed (d : Derives c env [a] (part ++ rest) rest) : Consumed a part := by
  cases a <;> try exact True.intro
  obtain ⟨t,eq,h⟩ := Notation.word_iff.mp d
  exact ⟨t,List.append_cancel_right eq,h⟩

/-- An upper bound on where the current prefix path could encounter
a changed test. This records each fixed word crossed along that rule. -/
inductive Blocked : List Atom → Stream → Prop
  | atStart (hit : sensitiveAtom a = true) : Blocked (a :: body) []
  | prior (past : Consumed a part) (next : Blocked body before) :
      Blocked (a :: body) (part ++ before)

theorem Blocked.nonempty (h : Blocked body before) : clear body = false := by
  induction h with
  | atStart hit => simp [clear,hit]
  | prior _ _ ih => simp [clear] at ih ⊢; exact fun _ => ih

private theorem Blocked.start (h : Blocked body before) (safe : clear body.tail = true) :
    before = [] := by
  cases h with
  | atStart => rfl
  | prior _ next =>
    change clear _ = true at safe
    exact Bool.noConfusion (next.nonempty.symm.trans safe)

private theorem Blocked.word (h : Blocked (.word text :: body) before) :
    ∃ t : Token, ∃ tail, before = t :: tail ∧ t.text.map Fin.val = text ∧ Blocked body tail := by
  cases h with
  | atStart bad => contradiction
  | prior past next =>
    obtain ⟨t,rfl,eq⟩ := past
    exact ⟨_,_,rfl,eq,next⟩

private theorem Blocked.header (h : Blocked body before) (ok : header body = true) :
    ∃ x y : Token, before = [x,y] ∧ x.text.map Fin.val = [102,111,114] ∧
      y.text.map Fin.val = [40] := by
  unfold LexicalDeterminism.header at ok
  split at ok
  · obtain ⟨x,_,rfl,first,h⟩ := h.word
    obtain ⟨y,_,rfl,second,h⟩ := h.word
    exact ⟨x,y,by rw [h.start ok],first,second⟩
  · contradiction

private theorem Blocked.awaitHeader (h : Blocked body before) (ok : awaitHeader body = true) :
    ∃ x y z : Token, before = [x,y,z] ∧ x.text.map Fin.val = [102,111,114] ∧
      y.text.map Fin.val = [97,119,97,105,116] ∧ z.text.map Fin.val = [40] := by
  unfold LexicalDeterminism.awaitHeader at ok
  split at ok
  · obtain ⟨x,_,rfl,first,h⟩ := h.word
    obtain ⟨y,_,rfl,second,h⟩ := h.word
    obtain ⟨z,_,rfl,third,h⟩ := h.word
    exact ⟨x,y,z,by rw [h.start ok],first,second,third⟩
  · contradiction

/-- A sensitive lookahead in a for header or expression statement has
a sibling alternative admitting the same token at that position. The
only residual case is a call to ExpressionStatement itself. -/
theorem fallback (site : Sensitive t u)
    (h : Blocked r.rhs before) (syn : syntactic nt = true)
    (mem : r ∈ productions c nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b) :
    Possible c t right env parent (.call nt args :: body) before ∨
      Blocked (.call nt args :: body) before := by
  have shapeOK := shape_rule syn mem
  simp only [shape,h.nonempty,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,List.contains_iff_mem] at shapeOK
  rcases shapeOK with ⟨owner,tail⟩|⟨owner,head⟩|⟨⟨rfl,guard⟩,head⟩
  · cases h.start tail
    rcases owner with rfl|rfl
    · exact .inr (.atStart rfl)
    · exact .inl (statement_path site)
  · obtain ⟨x,y,rfl,first,second⟩ := h.header head
    rcases owner with rfl|rfl
    · exact .inl (for_path site first second)
    · exact .inl (for_in_path site first second)
  · obtain ⟨x,y,z,rfl,first,second,third⟩ := h.awaitHeader head
    exact .inl (for_await_path site first second third (enabled _ _ guard))

end Ecma262.Grammar.LexicalDeterminism

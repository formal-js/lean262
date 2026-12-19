module

public import Ecma262.Grammar.LexicalDeterminism.Tests

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

def single : Atom → Bool
  | .look _ alts => alts.all guarded
  | .opt a => single a
  | _ => true

def isWord : Atom → Bool
  | .word _ => true
  | _ => false

def shielded : List Atom → Bool
  | [] => true
  | a :: body => (single a || body.any isWord) && shielded body

private def verified (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => shielded r.rhs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem verify (c : Config) : verified c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem protected_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    shielded r.rhs = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp (verify c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  exact List.all_eq_true.mp checks _ member

private theorem nonempty_word (d : Derivation c g env body ts rest)
    (has : body.any isWord = true) : ts ≠ rest := by
  induction d with
  | done => contradiction
  | word _ next _ =>
    obtain ⟨xs,eq⟩ := next.suffix
    intro same
    have len := congrArg List.length same
    rw [List.length_cons,eq,List.length_append] at len
    omega
  | chars _ next ih | call _ _ _ _ next _ ih =>
    obtain ⟨xs,eq⟩ := next.suffix
    intro same
    have len := congrArg List.length same
    rw [List.length_append,eq,List.length_append] at len
    have nil : xs.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp nil,List.nil_append] at eq
    exact ih has eq
  | char _ next _ | token _ next _ _ =>
    obtain ⟨xs,eq⟩ := next.suffix
    intro same
    have len := congrArg List.length same
    rw [List.length_cons,eq,List.length_append] at len
    omega
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih has
  | take _ ih => exact ih (Bool.or_eq_true_iff.mpr (.inr has))

def Permit (t : Token) (left right before : Stream) (body : List Atom) : Prop :=
  Stable t left right ∨ before ≠ [] ∨ shielded body = true ∧ SameAsync t left right

theorem Permit.tail (p : Permit t left right before (a :: body)) :
    Permit t left right before body :=
  p.imp_right fun h => h.imp_right fun h => ⟨(Bool.and_eq_true_iff.mp h.1).2,h.2⟩

/-- Transport a complete derivation up to a later token whose finite
lookahead observations agree on both continuations. -/
theorem preceding (d : Derivation c (productions c) env body ts rest)
    (syntaxOK : body.all valid = true)
    (permit : Permit t left right before body)
    (matched : ts = part ++ rest) (leftover : rest = before ++ t :: left) :
    Derives c env body (part ++ (before ++ t :: right)) (before ++ t :: right) := by
  induction d generalizing before part with
  | done =>
    have eq : part = [] := Ecma262.Grammar.LexicalAudit.suffixPart matched rfl
    subst part
    exact ⟨.done⟩
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 permit.tail tail leftover
    exact ⟨.word text h⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 permit.tail tail leftover
    exact ⟨.token lex h⟩
  | noLT same next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 permit.tail matched leftover
    refine ⟨.noLT ?_ h⟩
    rw [matched,leftover] at same
    cases part <;> cases before <;> exact same
  | look test next ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := ih more permit.tail matched leftover
    refine ⟨.look ?_ h⟩
    rw [matched,leftover,← List.append_assoc] at test
    rw [← test,← List.append_assoc]
    apply Eq.symm
    apply look_unchanged ok
    rcases permit with stable|ne|⟨shield,obs⟩
    · exact .inl stable
    · exact .inr (.inl (by simp [ne]))
    · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp shield).1 with short|word
      · exact .inr (.inr (.inr ⟨short,obs⟩))
      · have ne := nonempty_word next word
        have partNe : part ≠ [] := by
          rintro rfl
          exact ne matched
        exact .inr (.inl (by simp [partNe]))
  | skip next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 permit.tail matched leftover
    exact ⟨.skip h⟩
  | take next ih =>
    obtain ⟨h⟩ := ih syntaxOK permit matched leftover
    exact ⟨.take h⟩
  | @call nt rule env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,eq⟩ := next.suffix
    have partEq : part = chunk ++ front :=
      Ecma262.Grammar.LexicalAudit.suffixPart matched (by rw [eq,List.append_assoc])
    subst part
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := later more permit.tail eq leftover
    have htail : tail = (front ++ before) ++ t :: left := by
      rw [eq,leftover,List.append_assoc]
    obtain ⟨k⟩ := inner (valid_rule (Bool.and_eq_true_iff.mp syn).1 member)
      (part := chunk) (by
        rcases permit with stable|ne|⟨_,obs⟩
        · exact .inl stable
        · exact .inr (.inl (by simp [ne]))
        · exact .inr (.inr ⟨protected_rule (Bool.and_eq_true_iff.mp syn).1 member,obs⟩)) rfl htail
    rw [List.append_assoc] at k
    rw [List.append_assoc]
    exact ⟨.call member enabled k check h⟩
  | chars | char => contradiction

theorem acceptance (rule : syntaxRule nt r = true)
    (ok : acceptsPrefix c env r before t left) (right : Stream) :
    acceptsPrefix c env r before t right := Ecma262.Grammar.LexicalAudit.acceptance rule ok right

theorem transport
    (d : Reaches c t left env parent body before role gap kind)
    (syntaxOK : body.all valid = true)
    (stable : Stable t left right) :
    Reaches c t right env parent body before role gap kind := by
  induction d with
  | word h => exact .word h
  | token lex => exact .token lex
  | prior matched _ ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨d⟩ := matched
    exact .prior (preceding d (by simpa using ok) (.inl stable) rfl rfl) (ih more)
  | take _ ih =>
    have ok := (Bool.and_eq_true_iff.mp syntaxOK).1
    exact .take (ih (by simp only [List.all_cons,List.all_nil,Bool.and_true];exact ok))
  | call rule enabled check _ ih =>
    have syn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syntaxOK).1).1
    have good := syntax_rule syn rule
    exact .call rule enabled (acceptance good check right) (ih (valid_rule syn rule))
  | restricted _ ih =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syntaxOK).2).1
    exact .restricted (ih (by simpa using ok))

theorem token_transport (syn : syntactic goal = true)
    (d : atToken c goal args before t left role gap kind) (h : Stable t left right) :
    atToken c goal args before t right role gap kind :=
  transport d (by simp only [List.all_cons,List.all_nil,Bool.and_true];exact Bool.and_eq_true_iff.mpr ⟨syn,rfl⟩) h

theorem allow_transport (syn : syntactic goal = true)
    (ok : allowed c goal args before t left) (h : Stable t left right) :
    allowed c goal args before t right := by
  obtain ⟨_,_,_,d⟩ := ok
  exact ⟨_,_,_,token_transport syn d h⟩

theorem restriction_transport (syn : syntactic goal = true)
    (ok : restrictedToken c goal args before t left) (h : Stable t left right) :
    restrictedToken c goal args before t right := by
  obtain ⟨_,_,d⟩ := ok
  exact ⟨_,_,token_transport syn d h⟩

end Ecma262.Grammar.LexicalDeterminism

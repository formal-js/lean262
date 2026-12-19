module

public import Ecma262.Runtime.DynamicEarlyAuditSlashFirst

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Slash
open Grammar LexicalAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- A division must be followed by the right operand. At the end of
MultiplicativeOperator itself this is guaranteed by its caller. -/
private def follows (external : Bool) : List Atom → Bool
  | [] => external
  | .call nt _ :: _ => nt == .ExponentiationExpression
  | _ => false

private def valid (external : Bool) (rest : List Atom) : Atom → Bool
  | .word word => word != [47] || follows external rest
  | .call nt _ => nt != .MultiplicativeOperator || follows external rest
  | .opt a => valid external rest a
  | _ => true

private def check (external : Bool) : List Atom → Bool
  | [] => true
  | a :: rest => valid external rest a && check external rest

private def certificate (c : Config) := (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      let nt := NT.ofNat i
      (productions c nt).all fun r => check (nt == .MultiplicativeOperator) r.rhs

private theorem verified (c : Config) : certificate c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (syn : syntactic nt) (mem : row ∈ productions c nt) :
    check (nt == .MultiplicativeOperator) row.rhs = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have rows := List.all_eq_true.mp (verified c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at rows
  exact List.all_eq_true.mp rows _ mem

private theorem right (d : Derivation c (productions c) env body ts rest)
    (final : external = true → StartsOperand rest)
    (yes : follows external body) : StartsOperand ts := by
  cases body with
  | nil => cases d; exact final yes
  | cons a body =>
    cases a with
    | call nt args =>
      have eq : nt = .ExponentiationExpression := beq_iff_eq.mp yes
      subst nt
      exact operand d
    | _ => contradiction

def Valid (ts : Grammar.Stream) : Prop :=
  ∀ (left : Grammar.Stream) t rest, ts = left ++ t :: rest → t.text = [47] → StartsOperand rest

private theorem Valid.cons (ok : Valid ts) (t : Token) (head : t.text = [47] → StartsOperand ts) :
    Valid (t :: ts) := by
  rintro (_|⟨u,left⟩) x rest eq
  · cases eq; exact head
  · exact ok left x rest (List.cons.inj eq).2

private theorem derive (d : Derivation c (productions c) env body ts rest)
    (syn : body.all syntaxAtoms) (checked : check external body)
    (final : external = true → StartsOperand rest) (tail : Valid rest) : Valid ts := by
  induction d generalizing external with
  | done => exact tail
  | char | chars => contradiction
  | word text next ih =>
    obtain ⟨head,more⟩ := Bool.and_eq_true_iff.mp checked
    apply Valid.cons (ih (Bool.and_eq_true_iff.mp syn).2 more final tail)
    intro slash
    rw [←text,slash] at head
    exact right next final (Bool.or_eq_true_iff.mp head |>.resolve_left (by decide))
  | token lex _ _ ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syn
    apply Valid.cons (ih more (Bool.and_eq_true_iff.mp checked).2 final tail)
    exact fun bad => (token ok lex bad).elim
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp checked).2 final tail
  | take _ ih => exact ih syn checked final tail
  | @call nt _ _ _ _ _ _ _ member _ _ _ next first second =>
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp syn
    obtain ⟨hd,more⟩ := Bool.and_eq_true_iff.mp checked
    refine first (Bool.and_eq_true_iff.mp (syntax_rule ok member)).1 (rule ok member) ?_
      (second rest more final tail)
    intro tag
    obtain rfl := beq_iff_eq.mp tag
    exact right next final (Bool.or_eq_true_iff.mp hd |>.resolve_left (by decide))

/-- No syntactic derivation, including a parse after semicolon insertion,
places an asterisk-prefixed token or a semicolon immediately after '/'. -/
theorem syntax_valid (syn : syntactic goal) (p : Parse c goal args ts) : Valid ts := by
  apply derive p (by simpa [syntaxAtoms] using syn) (external := true)
  · simp [check,valid,follows]
  · intro _ t more eq; contradiction
  · rintro (_|⟨_,_⟩) _ _ _; all_goals contradiction

end Ecma262.Runtime.DynamicEarlyAudit.Slash

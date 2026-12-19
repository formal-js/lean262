module

public import Ecma262.Grammar.Chart.Failure.Roles
public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

def Stable (t : Token) (left right : Stream) : Prop :=
  ∀ p : Pair, p.matches t left = p.matches t right

theorem Stable.symm (h : Stable t xs ys) : Stable t ys xs := fun p => (h p).symm

theorem Stable.trans (a : Stable t xs ys) (b : Stable t ys zs) : Stable t xs zs :=
  fun p => (a p).trans (b p)

theorem stable_first (t : Token) (left right : Stream)
    (h : ∀ p : Pair, t.text.map Fin.val ≠ p.first) : Stable t left right := by
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [Pair.match_iff,h]

theorem stable_semi (left right : Stream) : Stable semi left right :=
  stable_first _ _ _ (by intro p;cases p <;> decide)

theorem stable_cons (t u : Token) (left right : Stream) : Stable t (u :: left) (u :: right) := by
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [Pair.match_iff]

private def encode : Look → Option (List (List Nat))
  | .word opts => some opts
  | .noLT => none

private def brief : List Look → Bool
  | [.word _] => true
  | seq => [Pair.asyncFunction,.asyncOf,.usingOf,.letBracket].any fun p =>
      seq.map encode == p.test.map encode

private def safe : Atom → Bool
  | .look _ alts => alts.all brief
  | .opt a => safe a
  | _ => true

private def verified (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all safe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem verify (c : Config) : verified c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

def valid (a : Atom) := syntaxAtoms a && safe a

theorem valid_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all valid = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp (verify c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  have ok := (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1
  exact List.all_eq_true.mpr fun a h => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp ok a h,List.all_eq_true.mp (List.all_eq_true.mp checks _ member) _ h⟩

private theorem invert {xs ys : List Look} (eq : xs.map encode = ys.map encode) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨e,h⟩ := List.cons.inj eq
      rw [ih h]
      cases x <;> cases y <;> simp_all [encode]

def immediate : List Look → Bool
  | [.word _] => true
  | _ => false

def guarded : List Look → Bool
  | [.word _] | [.word _,.noLT,.word _] => true
  | _ => false

def SameAsync (t : Token) (left right : Stream) : Prop :=
  Pair.asyncFunction.matches t left = Pair.asyncFunction.matches t right

private theorem sequence_eq (before : Stream) (ok : brief seq = true)
    (h : Stable t left right ∨ before ≠ [] ∨ immediate seq = true ∨
      (guarded seq = true ∧ SameAsync t left right)) :
    ahead seq (before ++ t :: left) = ahead seq (before ++ t :: right) := by
  unfold brief at ok
  split at ok
  · cases before <;> simp [ahead]
  · obtain ⟨p,_,eq⟩ := List.any_eq_true.mp ok
    cases invert (beq_iff_eq.mp eq)
    cases before with
    | nil =>
      rcases h with stable|nonempty|one|⟨guard,obs⟩
      · exact stable p
      · contradiction
      · cases p <;> contradiction
      · cases p <;> first | exact obs | contradiction
    | cons x xs =>
      cases xs <;> cases p <;> rfl

theorem look_unchanged (ok : valid (.look b alts) = true)
    (before : Stream)
    (h : Stable t left right ∨ before ≠ [] ∨ alts.all immediate = true ∨
      (alts.all guarded = true ∧ SameAsync t left right)) :
    alts.any (fun seq => ahead seq (before ++ t :: left)) =
      alts.any (fun seq => ahead seq (before ++ t :: right)) := by
  have all := (Bool.and_eq_true_iff.mp ok).2
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  refine exists_congr fun seq => and_congr_right fun mem => ?_
  apply iff_of_eq
  apply congrArg (· = true)
  apply sequence_eq before (List.all_eq_true.mp all seq mem)
  exact h.imp_right fun h => h.imp_right fun h =>
    h.imp (fun one => List.all_eq_true.mp one seq mem)
      (fun g => ⟨List.all_eq_true.mp g.1 seq mem,g.2⟩)

end Ecma262.Grammar.LexicalDeterminism

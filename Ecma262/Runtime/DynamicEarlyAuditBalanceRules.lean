module

public import Ecma262.Runtime.DynamicEarlyAuditBalanceTokens

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Balance
open Grammar LexicalAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Pair where | paren | brace

def Pair.left : Pair → Nat | .paren => 40 | .brace => 123
def Pair.right : Pair → Nat | .paren => 41 | .brace => 125

/-- Only the complete spelling of a token contributes to the balance. -/
def delta (k : Pair) (text : List Nat) : Int :=
  if text = [k.left] then 1 else if text = [k.right] then -1 else 0

def weight (k : Pair) : Atom → Int
  | .word w => delta k w
  | _ => 0

private def optional (k : Pair) : Atom → Bool
  | .opt a => weight k a == 0 && optional k a
  | _ => true

/-- `check` starts at the specified depth, tests every prefix and ends at
depth zero. Each optional atom must be neutral whether present or absent. -/
def check (k : Pair) : List Atom → Int → Bool
  | [], x => x == 0
  | a :: more, x =>
    let y := x + weight k a
    optional k a && 0 ≤ y && check k more y

def certificate (c : Config) (k : Pair) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => check k r.rhs 0

theorem checked (c : Config) (k : Pair) : certificate c k = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> cases k <;> rfl

theorem rule (k : Pair) (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    check k r.rhs 0 = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have rows := List.all_eq_true.mp (checked c k) _ index
  rw [Ecma262.Grammar.NT.ofNat_ctorIdx] at rows
  exact List.all_eq_true.mp rows _ member

theorem take_check (h : check k (.opt a :: body) x) : check k (a :: body) x := by
  simp only [check,weight,Int.add_zero,optional,Bool.and_eq_true,beq_iff_eq] at h ⊢
  simp only [h.1.1.1,Int.add_zero]
  exact ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩

theorem neutral_check (h : check k (a :: body) x) (zero : weight k a = 0) :
    check k body x := by
  simp only [check,zero,Int.add_zero,Bool.and_eq_true] at h
  exact h.2

theorem word_check (h : check k (.word w :: body) x) :
    0 ≤ x + delta k w ∧ check k body (x + delta k w) := by
  simp only [check,weight,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.2,h.2⟩

theorem optional_check (h : check k (.opt a :: body) x) : check k [a] 0 := by
  simp only [check,optional,Bool.and_eq_true,beq_iff_eq] at h
  simp only [check,h.1.1.1,h.1.1.2]
  rfl

theorem single_check (h : check k (a :: body) x) (zero : weight k a = 0) :
    check k [a] 0 := by
  rw [check] at h
  have opt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simp only [check,zero,opt]
  rfl

theorem next_check (h : check k (a :: body) x) :
    0 ≤ x + weight k a ∧ check k body (x + weight k a) := by
  rw [check] at h
  obtain ⟨prev,more⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp prev).2,more⟩

end Ecma262.Runtime.DynamicEarlyAudit.Balance

module

public import Ecma262.Runtime.SourceAgreement.Localization.Projection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar LexicalAudit

/-- A small, checkable inference for unit-width nonterminals. At zero
depth only bare token and word productions qualify. A further step
allows a single call, if every alternative at its target also qualifies. -/
def unitRule (c : Config) : Nat → List Atom → Bool
  | _, [.word _] | _, [.token ..] => true
  | n+1, [.call nt _] => (productions c nt).all fun r => unitRule c n r.rhs
  | _, _ => false

def unitWidth (c : Config) (nt : NT) :=
  (productions c nt).all fun r => unitRule c 2 r.rhs

private theorem unit_bound (d : Derivation c (productions c) env body ts rest)
    (h : unitRule c n body = true) : ts.length = 1 + rest.length := by
  induction d generalizing n with
  | done | char | chars | noLT | look | take | skip => cases n <;> contradiction
  | @word _ _ body _ _ _ _ next =>
    cases body with
    | nil => cases next;simp [Nat.add_comm]
    | cons => cases n <;> contradiction
  | @token _ _ _ body _ _ _ _ next =>
    cases body with
    | nil => cases next;simp [Nat.add_comm]
    | cons => cases n <;> contradiction
  | @call _ _ _ _ _ _ body _ mem _ sub _ next ih _ =>
    cases n with
    | zero => cases body <;> contradiction
    | succ n =>
      cases body with
      | cons => contradiction
      | nil =>
        cases next
        exact ih (n := n) (List.all_eq_true.mp h _ mem)

theorem Licensed.width_one (ok : unitWidth c nt = true) (h : Licensed c nt env ts rest xs) :
    ts.length = 1 := by
  obtain ⟨_,mem,_,_,d,rfl⟩ := h
  exact Nat.add_right_cancel ((List.length_append ..).symm.trans
    (unit_bound d (n := 2) (List.all_eq_true.mp ok _ mem)))

def variableTag (c : Config) : Tag → Bool
  | .call nt _ => !unitWidth c nt
  | _ => false

def variablePart (c : Config) : Atom → Bool
  | .call nt _ => !unitWidth c nt
  | .opt a => variablePart c a
  | _ => false

def variableCount (c : Config) (xs : List Node) := (xs.map tag).countP (variableTag c)

private theorem bound (d : Derivation c (productions c) env body ts rest) :
    variableCount c d.forest ≤ body.countP (variablePart c) := by
  unfold variableCount
  induction d with
  | done => exact Nat.le_refl _
  | word _ _ ih | token _ _ _ ih | char _ _ ih | chars _ _ ih | look _ _ ih | noLT _ _ ih =>
    simpa [Derivation.forest,List.countP_cons,tag,variableTag,variablePart] using ih
  | skip _ ih =>
    rw [List.countP_cons]
    exact Nat.le_trans ih (Nat.le_add_right ..)
  | take _ ih =>
    simp only [Derivation.forest,List.countP_cons,variablePart] at ih ⊢
    exact ih
  | call _ _ _ _ _ _ ih =>
    simp only [Derivation.forest,List.map_cons,List.countP_cons,tag,variableTag,variablePart]
    exact Nat.add_le_add_right ih _

private theorem fixed (a : Produced c x rest) (h : variableTag c (tag x) = false) :
    width x = 1 := by
  cases a with
  | word | token => rfl
  | call _ licensed =>
    simp [variableTag,tag] at h
    exact licensed.width_one h

private theorem no_variable (a : Supplied c xs rest) (h : variableCount c xs = 0) :
    (xs.map width).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [variableCount,List.map_cons,List.countP_cons,Nat.add_eq_zero_iff] at h
    have h' : variableTag c (tag x) = false := by
      cases eq : variableTag c (tag x)
      · rfl
      · simp [eq] at h
    simp [fixed a.head h',ih a.tail h.1,Nat.add_comm]



private theorem determined (a : Supplied c xs rest) (b : Supplied c ys rest)
    (tags : xs.map tag = ys.map tag) (enough : variableCount c xs ≤ 1)
    (total : (xs.map width).sum = (ys.map width).sum) :
    xs.map width = ys.map width := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj tags
      simp only [List.map_cons,List.sum_cons] at total
      simp only [variableCount,List.map_cons,List.countP_cons] at enough
      have size : width x = width y := by
        cases eq : variableTag c (tag x) with
        | false => rw [fixed a.head eq,fixed b.head (head ▸ eq)]
        | true =>
          rw [eq,ite_eq_left rfl] at enough
          have zero : variableCount c xs = 0 := by unfold variableCount;omega
          have l := no_variable a.tail zero
          have r := no_variable b.tail (by unfold variableCount; rw [←tail]; exact zero)
          have len := congrArg List.length tail
          simp only [List.length_map] at len
          omega
      have fewer : variableCount c xs ≤ 1 := by unfold variableCount; omega
      rw [List.map_cons,List.map_cons,size,ih a.tail b.tail tail fewer (by omega)]

/-- A segmentation difference needs at least two variable-width
children in one production. Optional calls count towards the bound
even though a particular derivation may omit them. -/
def canSplit (c : Config) (nt : NT) :=
  (productions c nt).any fun r => decide (2 ≤ r.rhs.countP (variablePart c))

theorem split_possible (syn : syntactic nt = true)
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys)
    (tags : xs.map tag = ys.map tag) (widths : xs.map width ≠ ys.map width) :
    canSplit c nt = true := by
  have total := congrArg List.length (p.span.trans q.span.symm)
  simp only [List.length_flatMap] at total
  have large : 2 ≤ variableCount c xs :=
    Nat.le_of_not_lt fun smaller => widths (determined (p.children syn) (q.children syn)
      tags (by omega) total)
  obtain ⟨r,mem,_,_,d,rfl⟩ := p
  exact List.any_eq_true.mpr ⟨r,mem,decide_eq_true (Nat.le_trans large (bound d))⟩

end Ecma262.Runtime.SourceAgreement.Localization

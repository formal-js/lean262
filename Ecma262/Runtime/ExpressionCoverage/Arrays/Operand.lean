module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.ArrayLiteralAudit.Translation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrays
open Grammar
open ArrayLiteralAudit (OperandSite Slot Item Elements Layout)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x y : Node} {path : List Nat} {s : OperandSite} {a : Slot}
    {xs ys : List Slot}

/-- A single operand or the operand of spread. Holes and the trailing
separator never contribute children to the expression recursion. -/
def Occurs (s : OperandSite) (slots : List Slot) : Prop :=
  .single s ∈ slots ∨ .spread s ∈ slots

theorem occurs_append : Occurs s (xs ++ ys) ↔ Occurs s xs ∨ Occurs s ys := by
  simp only [Occurs,List.mem_append]
  exact ⟨fun h => h.elim (Or.imp Or.inl Or.inl) (Or.imp Or.inr Or.inr),
    fun h => h.elim (Or.imp Or.inl Or.inl) (Or.imp Or.inr Or.inr)⟩

theorem occurs_holes : ¬ Occurs s [.holes n] := by simp [Occurs]

def Operand (x y : Node) : Prop :=
  ∃ path slots s, Layout x path slots ∧ Occurs s slots ∧ s.tree = y

def Ready (ctx : Context) (x : Node) : Prop :=
  ∀ y, Operand x y → Input ctx .AssignmentExpression y → Typed ctx y

private theorem item_position (p : Item x path a) (hit : Occurs s [a]) :
    sizeOf s.tree ≤ sizeOf x ∧
      ∃ pos, s.path = pos.reverse ++ path ∧ AnnexC.occurrence x pos = some s.tree := by
  cases p with
  | single =>
    simp [Occurs] at hit
    subst s
    exact ⟨Nat.le_refl _,[],rfl,rfl⟩
  | spread =>
    simp [Occurs] at hit
    subst s
    exact ⟨by simp; omega,[1],rfl,rfl⟩

private theorem positions (p : Elements x path xs) (hit : Occurs s xs) :
    sizeOf s.tree < sizeOf x ∧
      ∃ pos, s.path = pos.reverse ++ path ∧ AnnexC.occurrence x pos = some s.tree := by
  induction p with
  | first item =>
    obtain ⟨sm,pos,eq,found⟩ := item_position item hit
    exact ⟨by simp; omega,0::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
  | start _ item =>
    simp [Occurs] at hit
    obtain ⟨sm,pos,eq,found⟩ := item_position item (by simpa [Occurs] using hit)
    exact ⟨by simp; omega,1::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
  | more _ _ item ih =>
    rcases occurs_append.mp hit with left|right
    · obtain ⟨sm,pos,eq,found⟩ := ih left
      exact ⟨by simp; omega,0::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
    · obtain ⟨sm,pos,eq,found⟩ := item_position item right
      exact ⟨by simp; omega,2::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
  | middle _ _ _ item ih =>
    simp only [occurs_append,occurs_holes,or_false] at hit
    rcases hit with left|right
    · obtain ⟨sm,pos,eq,found⟩ := ih left
      exact ⟨by simp; omega,0::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
    · obtain ⟨sm,pos,eq,found⟩ := item_position item right
      exact ⟨by simp; omega,3::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩

/-- The template site path is the reversed path to the very same child
occurrence. Every such child is strictly smaller than its containing array. -/
theorem position (p : Layout x path xs) (hit : Occurs s xs) :
    sizeOf s.tree < sizeOf x ∧
      ∃ pos, s.path = pos.reverse ++ path ∧ AnnexC.occurrence x pos = some s.tree := by
  cases p with
  | empty | holes => simp [Occurs] at hit
  | list _ items _ | trailing _ items _ _ =>
    obtain ⟨sm,pos,eq,found⟩ := positions items hit
    exact ⟨by simp; omega,1::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
  | endGap _ items _ _ _ =>
    simp only [occurs_append,occurs_holes,or_false] at hit
    obtain ⟨sm,pos,eq,found⟩ := positions items hit
    exact ⟨by simp; omega,1::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩

theorem Operand.smaller (p : Operand x y) : sizeOf y < sizeOf x := by
  obtain ⟨_,_,_,shape,m,rfl⟩ := p
  exact (position shape m).1

theorem Operand.descendant (p : Operand x y) : ∃ path, AnnexC.occurrence x path = some y := by
  obtain ⟨_,_,_,shape,m,rfl⟩ := p
  obtain ⟨_,pos,_,found⟩ := position shape m
  exact ⟨pos,found⟩

end Ecma262.Runtime.ExpressionCoverage.Arrays

module

public import Ecma262.Runtime.SourceAgreement.Localization.Unary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Categories Layouts Nesting Enclosure

abbrev Word := List Nat
def spellingOf (t : Token) := t.text.map Fin.val
def dot : Word := [46]
def optional : Word := [63,46]
def newWord : Word := [110,101,119]
def superWord : Word := [115,117,112,101,114]
def importWord : Word := [105,109,112,111,114,116]
def barred : List Word := [dot,optional,newWord,superWord,importWord]

inductive Form
  | name | privateName | arguments | index | template
  deriving DecidableEq

def Form.property : Form → Bool
  | .name | .privateName => true
  | _ => false

def fromKind : Categories.Kind → Form
  | .privateName => .privateName
  | .exact [40] => .arguments
  | .exact [91] => .index
  | .noSubstitution | .templateHead => .template
  | _ => .name

def NotOptional (ts : Stream) := ∀ left t, ts = left ++ [t] → spellingOf t ≠ optional

structure Piece (ts : Stream) : Prop extends Whole ts where
  zero : depth ts = 0

theorem one (t : Token) (balanced : (stamp t).1 = 0) : Piece [t] := by
  refine ⟨⟨List.cons_ne_nil _ _,?_⟩,by rw [cons,balanced];rfl⟩
  rintro (_|⟨_,tail⟩) b eq ne _
  · contradiction
  · exact (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2

theorem Piece.tailEq (p : Piece xs) (q : Piece ys)
    (eq : a ++ xs = b ++ ys) : xs = ys :=
  p.toWhole.tail q.toWhole p.zero q.zero eq

theorem Piece.noEnd (p : Piece xs) (h : ∀ t tail, xs = t :: tail → spellingOf t ≠ optional) :
    NotOptional xs := by
  intro left t eq bad
  have q := one t (by unfold spellingOf at bad;rw [stamp,bad];rfl)
  have same := p.tailEq q (a := []) eq
  exact h _ _ same bad

structure Payload (ts : Stream) (form : Form) : Prop extends Piece ts where
  first : ∀ t tail, ts = t :: tail →
    fromKind (kind (spellingOf t)) = form ∧ spellingOf t ≠ optional ∧ spellingOf t ≠ [123]

theorem Payload.noEnd (p : Payload xs x) : NotOptional xs :=
  p.toPiece.noEnd fun t tail e => (p.first t tail e).2.1

theorem Payload.unique (p : Payload xs x) (q : Payload ys y)
    (eq : a ++ xs = b ++ ys) : xs = ys ∧ x = y := by
  obtain rfl := p.toPiece.tailEq q.toPiece eq
  cases xs with
  | nil => exact (p.present rfl).elim
  | cons t tail => exact ⟨rfl,(p.first _ _ rfl).1.symm.trans (q.first _ _ rfl).1⟩

/-- Dots are obligatory for a named or private property on an existing
chain. A fresh optional chain always has a leading optional punctuator. -/
structure Step where
  form : Form
  starts : Bool
  width : Nat
  deriving DecidableEq

def Mark (s : Step) (ts : Stream) :=
  if s.starts then ∃ t, ts = [t] ∧ spellingOf t = optional
  else if s.form.property then ∃ t, ts = [t] ∧ spellingOf t = dot
  else ts = []

structure Trailer (ts : Stream) (s : Step) : Prop where
  size : ts.length = s.width
  parts : ∃ leading part, ts = leading ++ part ∧ Mark s leading ∧ Payload part s.form

theorem Trailer.nonempty (p : Trailer ts s) : ts ≠ [] := by
  obtain ⟨_,_,rfl,_,part⟩ := p.parts
  exact fun eq => part.present (List.append_eq_nil_iff.mp eq).2

theorem Trailer.noEnd (p : Trailer ts s) (pre : Stream) : NotOptional (pre ++ ts) := by
  obtain ⟨a,b,rfl,_,part⟩ := p.parts
  intro left t eq bad
  have single := one t (by unfold spellingOf at bad;rw [stamp,bad];rfl)
  rw [←List.append_assoc] at eq
  have same := part.toPiece.tailEq single eq
  exact part.noEnd [] t same bad


private theorem singleton (eq : a ++ [x] = b ++ [y]) : a = b ∧ x = y :=
  ⟨(List.append_inj' eq rfl).1,(List.cons.inj (List.append_inj' eq rfl).2).1⟩

theorem Mark.unique (p : Mark x a) (q : Mark y b) (eq : pre ++ a = prior ++ b)
    (same : x.form = y.form) (u : NotOptional pre) (v : NotOptional prior) :
    pre = prior ∧ x.starts = y.starts := by
  unfold Mark at p q
  rw [same] at p
  cases ex : x.starts <;> cases ey : y.starts <;> rw [ex] at p <;> rw [ey] at q <;>
    simp only [Bool.false_eq_true,ite_true,ite_false] at p q
  · split at p <;> rename_i e
    · rw [ite_eq_left e] at q
      obtain ⟨_,rfl,_⟩ := p
      obtain ⟨_,rfl,_⟩ := q
      exact ⟨(singleton eq).1,rfl⟩
    · rw [ite_eq_right e] at q
      simp [p,q] at eq
      exact ⟨eq,rfl⟩
  · obtain ⟨_,rfl,k⟩ := q
    split at p
    · obtain ⟨_,rfl,h⟩ := p
      cases (singleton eq).2
      exact (show dot ≠ optional from by decide) (h.symm.trans k) |>.elim
    · rw [p,List.append_nil] at eq
      exact (u _ _ eq k).elim
  · obtain ⟨_,rfl,k⟩ := p
    split at q
    · obtain ⟨_,rfl,h⟩ := q
      cases (singleton eq).2
      exact (show dot ≠ optional from by decide) (h.symm.trans k) |>.elim
    · rw [q,List.append_nil] at eq
      exact (v _ _ eq.symm k).elim
  · obtain ⟨_,rfl,_⟩ := p
    obtain ⟨_,rfl,_⟩ := q
    exact ⟨(singleton eq).1,rfl⟩

theorem Trailer.unique (p : Trailer xs x) (q : Trailer ys y)
    (u : NotOptional a) (v : NotOptional b) (eq : a ++ xs = b ++ ys) :
    a = b ∧ x = y := by
  obtain ⟨_,_,rfl,m,i⟩ := p.parts
  obtain ⟨_,_,rfl,n,j⟩ := q.parts
  have full := eq
  rw [←List.append_assoc,←List.append_assoc] at eq
  obtain ⟨rfl,same⟩ := i.unique j eq
  obtain ⟨rfl,starts⟩ := m.unique n (List.append_cancel_right eq) same u v
  have sizes := p.size.symm.trans ((congrArg List.length (List.append_cancel_left full)).trans q.size)
  cases x;cases y
  exact ⟨rfl,by cases same;cases starts;cases sizes;rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Chains

module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Semis

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting

def awaitWord := [97,119,97,105,116]
def stmt := Atom.call .Statement Statements.yAr

def framed (c : Config) (tail : List Atom) :=
  Enclosure.isolated c 0 tail && check 0 0 tail &&
    tail.all (fun a => match a with | .token .. => false | _ => true)

def checkHeader (c : Config) : List Atom → Bool
  | .word [40] :: tail => framed c (.word [40] :: tail)
  | .word [97,119,97,105,116] :: .word [40] :: tail => framed c (.word [40] :: tail)
  | _ => false

def checkRow (c : Config) (row : List Atom) :=
  match row.reverse with
  | last :: pre => last == stmt && match pre.reverse with
    | .word [102,111,114] :: tail => checkHeader c tail
    | _ => false
  | _ => false

theorem verify (c : Config) (goal : nt ∈ [NT.ForStatement,.ForInOfStatement]) :
    (rows c nt).all (checkRow c) := by
  simp at goal
  rcases goal with rfl|rfl
  · rfl
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem ending (p : Fits c env row xs) (sup : Supplied c xs rest)
    (eq : row.reverse = stmt :: pre) :
    ∃ ys body sub, xs = ys ++ [.production .Statement body (bindArgs c env Statements.yAr) sub] ∧
      Fits c env pre.reverse ys ∧ Licensed c .Statement (bindArgs c env Statements.yAr) body rest sub := by
  have h := p.reverse
  rw [eq] at h
  generalize back : xs.reverse = zs at h
  cases h with
  | @call _ _ body sub _ _ nodes _ _ tail =>
    have same := congrArg List.reverse back
    rw [List.reverse_reverse,List.reverse_cons] at same
    have last := sup nodes.reverse _ [] same
    cases last with
    | call _ license => exact ⟨_,_,_,same,tail.reverse,license⟩

def Enclosed (front : Stream) :=
  ∃ (op : Token) (inside : Stream), op.text.map Fin.val = [40] ∧
    (front = op :: inside ∨ ∃ a : Token, front = a :: op :: inside ∧ a.text.map Fin.val = awaitWord) ∧
    Enclosure.Whole (op :: inside) ∧ depth (op :: inside) = 0

private theorem enclosed (f : Fits c env (.word [40] :: tail) xs)
    (ok : framed c (.word [40] :: tail)) :
    ∃ (op : Token) (inside : Stream), op.text.map Fin.val = [40] ∧ xs.flatMap Node.span = op :: inside ∧
      Enclosure.Whole (op :: inside) ∧ depth (op :: inside) = 0 := by
  obtain ⟨both,other⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨iso,valid⟩ := Bool.and_eq_true_iff.mp both
  have whole := Enclosure.whole f iso
  have zero := (Statements.Semi.through f valid other).balance
  obtain ⟨op,ys,rfl,word,_⟩ := Holes.stripWord f
  exact ⟨op,_,word,rfl,whole,zero⟩

private theorem shape (f : Fits c env row xs) (ok : checkHeader c row) :
    Enclosed (xs.flatMap Node.span) := by
  unfold checkHeader at ok
  split at ok
  · obtain ⟨_,_,w,eq,whole,zero⟩ := enclosed f ok
    exact ⟨_,_,w,.inl eq,whole,zero⟩
  · obtain ⟨a,ys,rfl,key,g⟩ := Holes.stripWord f
    obtain ⟨op,tail,w,eq,whole,zero⟩ := enclosed g ok
    exact ⟨_,_,w,.inr ⟨a,by simp [Node.span,eq],key⟩,whole,zero⟩
  · contradiction

theorem header (p : Licensed c nt env ts rest xs)
    (goal : nt ∈ [NT.ForStatement,.ForInOfStatement]) :
    ∃ front body sub, ts = front ++ body ∧
      (∃ (t op : Token) (inside : Stream), op.text.map Fin.val = [40] ∧
        (front = t :: op :: inside ∨ ∃ a : Token, front = t :: a :: op :: inside ∧
          a.text.map Fin.val = [97,119,97,105,116]) ∧
        Enclosure.Whole (op :: inside) ∧ depth (op :: inside) = 0) ∧
      Licensed c .Statement (bindArgs c env Statements.yAr) body rest sub := by
  have syn : LexicalAudit.syntactic nt := by simp at goal; rcases goal with rfl|rfl <;> rfl
  obtain ⟨row,m,f⟩ := layout syn p
  have ok := List.all_eq_true.mp (verify c goal) _ m
  unfold checkRow at ok
  split at ok
  · rename_i a pre eq
    obtain ⟨same,check⟩ := Bool.and_eq_true_iff.mp ok
    rw [beq_iff_eq.mp same] at eq
    obtain ⟨ys,body,sub,eq',fits,good⟩ := ending f (p.children syn) eq
    split at check
    · rename_i tail parts
      rw [parts] at fits
      obtain ⟨first,zs,rfl,_,more⟩ := Holes.stripWord fits
      obtain ⟨op,inside,w,pre,whole,zero⟩ := shape more check
      refine ⟨first :: zs.flatMap Node.span,body,sub,?_,⟨first,op,inside,w,?_,whole,zero⟩,good⟩
      · rw [← p.span,eq']; simp [Node.span]
      rcases pre with eq|⟨a,eq,h⟩
      · exact .inl (by rw [eq])
      exact .inr ⟨a,by rw [eq],h⟩
    · contradiction
  · contradiction

end Ecma262.Runtime.SourceAgreement.Localization.ForSites

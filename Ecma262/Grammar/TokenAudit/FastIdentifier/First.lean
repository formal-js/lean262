module

public import Ecma262.Grammar.TriviaAudit.Goals
public import Ecma262.Grammar.TokenAudit.Common
public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.RawName
open LexicalAudit
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

open ParseFailure (Closed excludesFirst)

/-- The non-hash cases include all token competitors except the four
IdentifierName nonterminals. Add the two alternatives beginning in '#'. -/
def others := TriviaAudit.nonHash.drop 4 ++ [.PrivateIdentifier,.HashbangComment]

def blocks : List Atom → Bool
  | .call n _ :: _ => others.contains n
  | .char .space :: _ => true
  | .chars (n::_) :: _ => !(identifierCharAllowed true (Fin.ofNat 0x110000 n))
  | .opt (.call n _) :: more => others.contains n && blocks more
  | _ => false

theorem checked (c : Config) :
    others.all (fun n => (productions c n).all fun rule => blocks rule.rhs) = true := by
  rcases c with ⟨_|_,_|_,s,u,n,k⟩ <;> rfl

private def spaces : List Nat :=
  [32,160,5760,8239,8287,12288,8192,8193,8194,8195,8196,8197,8198,8199,8200,8201,8202]

private theorem disjoint : spaces.all (fun n =>
    !identifierCharAllowed true (Fin.ofNat 0x110000 n)) = true := by decide +kernel

theorem not_space (ok : identifierCharAllowed true p) : Class.space.accepts p = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have inside : p.val ∈ spaces := by
    simp only [Class.accepts,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq,List.mem_cons,
      List.not_mem_nil,or_false] at yes
    simp only [spaces,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have h := List.all_eq_true.mp disjoint _ inside
  have rep : Fin.ofNat 0x110000 p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  simp [rep,ok] at h

private theorem first {body : List Atom} (ok : identifierCharAllowed true p)
    (test : blocks body) : excludesFirst others p body := by
  induction body with
  | nil => contradiction
  | cons x xs ih =>
    cases x <;> try contradiction
    case call => exact test
    case chars ns =>
      cases ns with
      | nil => contradiction
      | cons n ns =>
        simp only [excludesFirst,bne_iff_ne]
        rintro rfl
        have rep : Fin.ofNat 0x110000 p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
        simp [blocks,rep,ok] at test
    case char k =>
      cases k <;> try contradiction
      simp [excludesFirst,not_space ok]
    case opt a =>
      cases a <;> try contradiction
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp test).1,
        ih (Bool.and_eq_true_iff.mp test).2⟩

theorem closed (c : Config) (ok : identifierCharAllowed true p) : Closed c others p := by
  apply List.all_eq_true.mpr
  intro n mem
  apply List.all_eq_true.mpr
  intro row rule
  exact first ok (List.all_eq_true.mp (List.all_eq_true.mp (checked c) _ mem) _ rule)


end Ecma262.Grammar.TokenAudit.RawName

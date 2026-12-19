module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Semis

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export
open Grammar Layouts Statements

def functionWord := [102,117,110,99,116,105,111,110]
def classWord := [99,108,97,115,115]
def asyncWord := [97,115,121,110,99]
def defaultWord := [100,101,102,97,117,108,116]

def alternatives : List (List Look) :=
  [[.word [functionWord]],[.word [asyncWord],.noLT,.word [functionWord]],[.word [classWord]]]

def isDefault := ahead [.word [defaultWord]]

/-- Mirrors the exact three lookahead alternatives of the default
export grammar, including the intervening line terminator restriction. -/
def head (ts : Stream) : Option NT :=
  if ahead [.word [functionWord]] ts || ahead [.word [asyncWord],.noLT,.word [functionWord]] ts then
    some .HoistableDeclaration
  else if ahead [.word [classWord]] ts then some .ClassDeclaration else none

theorem expression (no : alternatives.any (fun a => ahead a ts) = false) :
    head ts = none := by
  simp only [alternatives,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff] at no
  simp [head,no.1,no.2.1,no.2.2]

private def fixed (w : List Nat) : Option NT :=
  if w = functionWord then some .HoistableDeclaration
  else if w = classWord then some .ClassDeclaration else none

private def following : List Atom → Bool
  | .noLT :: .word w :: _ => w == functionWord
  | _ => false

private def checks (c : Config) (goal : Option NT) : Nat → List Atom → Bool
  | _, .word w :: more =>
    if w = asyncWord then (goal == some .HoistableDeclaration && following more)
    else (w != defaultWord && goal == fixed w)
  | n+1, .call nt _ :: _ => (productions c nt).all (fun r => checks c goal n r.rhs)
  | _, _ => false

private theorem checked (d : Derivation c (productions c) env row ts rest)
    (ok : checks c goal n row) : isDefault ts = false ∧ head ts = goal := by
  induction d generalizing n with
  | word e next =>
    rw [checks] at ok
    split at ok
    · rename_i async
      obtain ⟨k,more⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := beq_iff_eq.mp k
      cases next with
      | noLT line next =>
        cases next with
        | word h _ =>
          have a := e.trans async
          have b : _ = functionWord := h.trans (beq_iff_eq.mp more)
          simp only [isDefault,head,ahead,a,b,line]
          decide
        | _ => contradiction
      | _ => contradiction
    · rename_i notAsync
      obtain ⟨ne,k⟩ := Bool.and_eq_true_iff.mp ok
      have notDefault := bne_iff_ne.mp ne
      rw [beq_iff_eq.mp k]
      simp [isDefault,head,ahead,e,notAsync,notDefault,fixed,eq_comm]
  | call m _ _ _ _ ih _ =>
    cases n with
    | zero => contradiction
    | succ n => exact ih (List.all_eq_true.mp ok _ m)
  | _ => cases n <;> contradiction

set_option maxRecDepth 4000 in
theorem classified (p : Licensed c nt env ts rest xs)
    (ok : (productions c nt).all fun r => checks c goal 2 r.rhs) :
    isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = goal := by
  obtain ⟨_,m,_,_,d,_⟩ := p
  exact checked d (List.all_eq_true.mp ok _ m)

theorem hoistable (p : Licensed c .HoistableDeclaration env ts rest xs) :
    isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = some .HoistableDeclaration :=
  classified p rfl

theorem classDecl (p : Licensed c .ClassDeclaration env ts rest xs) :
    isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = some .ClassDeclaration :=
  classified p rfl

theorem lexical (p : Licensed c .LexicalDeclaration env ts rest xs) :
    isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = none :=
  classified p rfl

theorem variableStmt (p : Licensed c .VariableStatement env ts rest xs) :
    isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = none :=
  classified p rfl

theorem direct (d : Derivation c (productions c) env row ts rest)
    (h : checks c none 2 row) :
    isDefault ts = false ∧ head ts = none := checked d h

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export

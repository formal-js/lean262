module

public import Ecma262.Runtime.JSONAgreement.Expression

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar SourceAgreement.Localization
open Chart.LexicalTotal.Rank (nullable allowed emptyAtom bounds zero)

variable {ts rest : Stream} {nt childNT : NT} {env : Env} {args : List Argument}
  {semi : Token} {l r : Token}

/-- The FIRST exclusions suffice for statement and declaration choices
even before requiring balance of the full ExpressionStatement. -/
def First (nt childNT : NT) (args : List Argument) : Prop :=
  ((productions {} nt).filter fun r => !ParseFailure.excludesFirst excluded 40 r.rhs) =
    [⟨[],[.call childNT args],.always⟩]

theorem First.direct (pair : Pair ts) (route : First nt childNT args) :
    Direct nt env childNT (bindArgs {} env args) (ts ++ [semi]) [] := by
  rintro xs ⟨r,row,_,_,d,rfl⟩
  obtain ⟨t,tail,rfl,left⟩ := pair.starts
  have usable : (!ParseFailure.excludesFirst excluded 40 r.rhs) = true := by
    cases bad : ParseFailure.excludesFirst excluded 40 r.rhs
    · rfl
    · exact False.elim (no_start d bad ⟨t,(tail ++ [semi]) ++ [],rfl,left⟩)
  have mem : r ∈ ((productions {} nt).filter fun a =>
      !ParseFailure.excludesFirst excluded 40 a.rhs) := List.mem_filter.mpr ⟨row,usable⟩
  rw [route,List.mem_singleton] at mem
  subst r
  exact singleCall d

abbrev passStatement : List Argument := [.pass .Yield,.pass .Await,.pass .Return]

private theorem no_more (pair : Pair ts)
    (d : Derivation {} (productions {}) env
      [.call .StatementList passStatement, .call .StatementListItem passStatement]
      ((ts ++ [semi]) ++ []) []) : False := by
  generalize eq : (ts ++ [semi]) ++ [] = src at d
  cases d with
  | @call _ row _ _ part mid _ _ mem enabled sub check next =>
    rw [List.append_nil] at eq
    have ne : mid ≠ [] := by
      intro nil
      subst mid
      have bad := zero (lex := false) next rfl rfl
      contradiction
    have pos : part ≠ [] := nonempty mem rfl sub
    have balanced := Parens.balanced_rule rfl mem sub 0
    have same : ts = part := by
      rcases List.append_eq_append_iff.mp eq with ⟨extra,a,b⟩|⟨extra,a,b⟩
      · have more : extra = [] := by
          have size := congrArg List.length b
          have positive := List.length_pos_iff.mpr ne
          simp at size
          apply List.length_eq_zero_iff.mp
          omega
        subst extra
        simpa using a.symm
      · have more := pair.whole a pos balanced
        subst extra
        simpa using a
    subst part
    exact excluded_pair (nt := .StatementList) ⟨_,mem,enabled,check,sub,rfl⟩ rfl pair

theorem list_direct (pair : Pair ts) :
    Direct .StatementList env .StatementListItem (bindArgs {} env passStatement)
      (ts ++ [semi]) [] := by
  rintro xs ⟨r,row,_,_,d,rfl⟩
  change r ∈ rulesStatementList at row
  simp only [rulesStatementList,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl
  · exact singleCall d
  · exact False.elim (no_more pair d)

theorem script_direct :
    Direct .Script env .ScriptBody clear (ts ++ [semi]) [] := by
  rintro xs ⟨r,row,_,_,d,rfl⟩
  change r ∈ rulesScript at row
  cases List.mem_singleton.mp row
  generalize eq : (ts ++ [semi]) ++ [] = src at d
  cases d with
  | skip next => cases next; simp at eq
  | take next =>
    cases eq
    exact singleCall next

theorem statement (det : Determined .Expression inner ts [semi]) :
    Determined .ExpressionStatement clear (ts ++ [semi]) [] := by
  have shape {xs} (h : Licensed {} .ExpressionStatement clear (ts ++ [semi]) [] xs) :
      ∃ kids, xs = surround none (.production .Expression ts inner kids) semi ∧
        Licensed {} .Expression inner ts [semi] kids := by
    obtain ⟨r,row,_,_,d,rfl⟩ := h
    change r ∈ rulesExpressionStatement at row
    cases List.mem_singleton.mp row
    generalize eq : (ts ++ [semi]) ++ [] = src at d
    cases d with
    | look _ rest =>
      rw [List.append_nil] at eq
      cases eq
      exact readExpression rest (by funext p;cases p <;> rfl)
  intro xs ys x y left right a b
  obtain ⟨_,rfl,p⟩ := shape left
  obtain ⟨_,rfl,q⟩ := shape right
  obtain ⟨_,rfl,u⟩ := surround_refined a rfl
  obtain ⟨_,rfl,v⟩ := surround_refined b rfl
  rw [det p q u v]

/-- Every Script on the wrapped stream has exactly one statement.
A prefix that reached the end of the pair without its semicolon
could not be a StatementList. -/
theorem script (pair : Pair ts) (det : Grouped clear ts) :
    Determined .Script clear (ts ++ [semi]) [] := by
  refine script_direct.transfer (fun _ => rfl) ?_
  refine (First.direct (nt := .ScriptBody) pair rfl).transfer (fun _ => rfl) ?_
  refine (list_direct pair).transfer (fun _ => rfl) ?_
  refine (First.direct (nt := .StatementListItem) pair rfl).transfer (fun _ => rfl) ?_
  refine (First.direct (nt := .Statement) pair rfl).transfer (fun _ => rfl) ?_
  have eq : bindArgs {} (bindArgs {} (bindArgs {} (bindArgs {} clear
      [.off .Yield,.off .Await,.off .Return]) passStatement) passStatement)
        [.pass .Yield,.pass .Await] = clear := by funext p; cases p <;> rfl
  rw [eq]
  exact statement (expression pair det)

/-- The only remaining possible ambiguity is inside the grouping
replacement. The original cover is not an alternative once a complete
supplemental derivation is required. -/
theorem unique_script (left : l.text = [40]) (right : r.text.map Fin.val = [41])
    (inside : Interior ts) (det : Determined .Expression inner ts [r])
    (p q : Parse {} .Script [] ((l :: (ts ++ [r])) ++ [semi]))
    (a : FullyRefines {} (root p) x) (b : FullyRefines {} (root q) y) :
    x = y := by
  obtain ⟨_,eq,first⟩ := licensed_root p
  obtain ⟨_,eq',second⟩ := licensed_root q
  rw [eq] at a
  rw [eq'] at b
  have pair : Pair (l :: (ts ++ [r])) := ⟨l,ts,r,rfl,left,right,inside⟩
  exact script pair (grouped det) first second a b

end Ecma262.Runtime.JSONAgreement

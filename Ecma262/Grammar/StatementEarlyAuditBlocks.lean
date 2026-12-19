module

public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.StatementEarlyAudit
open LegacyFunctions StatementErrors SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Every occurrence of a repeated lexical name must come from an
ordinary function. Non-functions may bind any number of distinct names,
provided none is duplicated anywhere in this Block or CaseBlock. -/
def OrdinaryDuplicates (lex : List JSString) (decls : List Node) : Prop :=
  ∀ d ∈ decls, d.symbol ≠ some .FunctionDeclaration →
    ∃ names, boundNames d = .ok names ∧ ∀ name ∈ names, lex.count name ≤ 1

def Separated (lex vars : List JSString) : Prop := ∀ name ∈ lex, name ∉ vars

def BlockNames (n : Node) (legacy : Bool) : Prop :=
  ∃ lex, lexicallyDeclaredNames n = .ok lex ∧ ∃ vars, varDeclaredNames n = .ok vars ∧
    Separated lex vars ∧ (lex.Nodup ∨
      (legacy = true ∧ ∃ decls, lexicallyScopedDeclarations n = .ok decls ∧
        OrdinaryDuplicates lex decls))

private theorem repeated {n : Node} {lex vars : List JSString} {ds : List Node}
    (decls : lexicallyScopedDeclarations n = .ok ds)
    (left : lexicallyDeclaredNames n = .ok lex) (right : varDeclaredNames n = .ok vars)
    (repeatName : ¬lex.Nodup) (disjoint : lex.any vars.contains = false) :
    validBlock n true = .ok true ↔ OrdinaryDuplicates lex ds := by
  simp only [validBlock,decls,left,right,repeatName,disjoint,Bind.bind,Except.bind,
    Bool.false_eq_true,ite_false,ite_true,OrdinaryDuplicates]
  clear decls
  induction ds with
  | nil => simp; rfl
  | cons d ds ih =>
    simp only [List.forIn_cons,List.forall_mem_cons]
    by_cases fn : d.symbol = some .FunctionDeclaration
    · simp only [fn,bne_self_eq_false,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false,
        false_implies,true_and]
      exact ih
    · have diff : (d.symbol != some .FunctionDeclaration) = true := by simp [fn]
      simp only [diff,ite_true,fn,ne_eq,not_false_eq_true,true_implies]
      cases boundNames d with
      | error err => simp; exact fun h => nomatch h
      | ok names =>
        dsimp only
        cases bad : names.any (fun name => decide (lex.count name > 1)) with
        | false =>
          have safe : ∀ name ∈ names, lex.count name ≤ 1 := by simpa using bad
          simp only [Bool.false_eq_true,ite_false,Except.ok.injEq,exists_eq_left']
          rw [and_iff_right safe]
          exact ih
        | true =>
          have unsafeName : ¬∀ name ∈ names, lex.count name ≤ 1 := by simpa using bad
          simp only [ite_true,Except.ok.injEq,exists_eq_left',unsafeName,false_and,iff_false]
          exact fun h => nomatch h

theorem block_names (n : Node) (legacy : Bool) :
    validBlock n legacy = .ok true ↔ BlockNames n legacy := by
  unfold BlockNames
  cases left : lexicallyDeclaredNames n with
  | error err => simp [validBlock,left,Bind.bind,Except.bind]
  | ok lex =>
    cases right : varDeclaredNames n with
    | error err => simp [validBlock,left,right,Bind.bind,Except.bind]
    | ok vars =>
      simp only [Except.ok.injEq,exists_eq_left']
      cases disjoint : lex.any vars.contains with
      | true =>
        have clash : ¬Separated lex vars := by simpa [Separated] using disjoint
        simp only [validBlock,left,right,Bind.bind,Except.bind,disjoint,ite_true,clash,
          false_and,iff_false]
        exact fun h => nomatch h
      | false =>
        have free : Separated lex vars := by simpa [Separated] using disjoint
        simp only [free,true_and]
        by_cases nodup : lex.Nodup
        · simp only [nodup,true_or,iff_true,validBlock,left,right,disjoint,ite_true,
            Bool.false_eq_true,ite_false,Bind.bind,Except.bind]
          rfl
        simp only [nodup,false_or]
        cases legacy with
        | false =>
          simp only [validBlock,left,right,disjoint,nodup,Bind.bind,Except.bind,Bool.false_eq_true,
            ite_false,false_and,iff_false]
          exact fun h => nomatch h
        | true =>
          cases decls : lexicallyScopedDeclarations n with
          | error err =>
            simp [validBlock,left,right,disjoint,nodup,decls,Bind.bind,Except.bind]
          | ok ds =>
            simp only [true_and,Except.ok.injEq,exists_eq_left']
            exact repeated decls left right nodup disjoint

variable {n d : Node} {legacy : Bool} {lex vars names : List JSString} {decls : List Node}
    {cfg : Config} {callTargets catchVariables : Bool}

theorem block_node (tag : n.symbol = some .Block ∨ n.symbol = some .CaseBlock) :
    validStatementNode cfg callTargets catchVariables n = .ok () ↔
      BlockNames n (cfg.annexB && !(cfg.strict || cfg.moduleGoal)) := by
  rw [← block_names,Bool.and_comm,Bool.or_comm]
  unfold validStatementNode
  rcases tag with tag|tag <;> rw [tag] <;> dsimp only <;>
    cases validBlock n (!(cfg.moduleGoal || cfg.strict) && cfg.annexB) with
    | error err => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
    | ok pass =>
      cases pass
      · exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
      · exact iff_of_true rfl rfl

private theorem count_limit (ok : lex.Nodup) (x : JSString) : lex.count x ≤ 1 := by
  induction lex with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp ok
    by_cases eq : y = x
    · subst y; simp [List.count_eq_zero_of_not_mem off]
    · simpa [List.count_cons,eq] using ih rest

/-- Across any two portions of the shared scope (in particular, the
clauses before and after default), a common name forces Annex B and
ordinary-function provenance at *every* contributing declaration. -/
theorem BlockNames.crossing {before after : List JSString} {x : JSString}
    (ok : BlockNames n legacy) (left : lexicallyDeclaredNames n = .ok (before ++ after))
    (a : x ∈ before) (b : x ∈ after) :
    legacy = true ∧ ∃ ds, lexicallyScopedDeclarations n = .ok ds ∧
      ∀ d ∈ ds, ∀ names, boundNames d = .ok names → x ∈ names →
        d.symbol = some .FunctionDeclaration := by
  obtain ⟨_,read,_,_,_,reason⟩ := ok
  cases read.symm.trans left
  have many : 1 < (before ++ after).count x := by
    rw [List.count_append]
    have := List.count_pos_iff.mpr a
    have := List.count_pos_iff.mpr b
    omega
  rcases reason with unique|⟨legacy,ds,dsRead,onlyFns⟩
  · exact False.elim (Nat.not_lt.mpr (count_limit unique x) many)
  refine ⟨legacy,ds,dsRead,?_⟩
  intro d mem names declared bound
  by_cases fn : d.symbol = some .FunctionDeclaration
  · exact fn
  obtain ⟨_,readNames,few⟩ := onlyFns d mem fn
  cases readNames.symm.trans declared
  exact False.elim (Nat.not_lt.mpr (few x bound) many)

/-- Script and function top-level declarations have no duplicate
exception. Even in web mode, this test admits no overlap. -/
theorem scope_names (n : Node) : checkScope n = .ok () ↔ BlockNames n false := by
  unfold BlockNames
  cases left : lexicallyDeclaredNames n with
  | error err => simp [checkScope,left,Bind.bind,Except.bind]
  | ok lex =>
    cases right : varDeclaredNames n with
    | error err => simp [checkScope,left,right,Bind.bind,Except.bind]
    | ok vars =>
      simp only [Except.ok.injEq,exists_eq_left',Bool.false_eq_true,false_and,or_false]
      have without : Separated lex vars ↔ lex.any vars.contains = false := by simp [Separated]
      rw [without]
      by_cases ok : lex.Nodup <;> cases overlap : lex.any vars.contains <;>
        simp [checkScope,left,right,ok,overlap,Bind.bind,Except.bind] <;>
        first | rfl | exact fun h => nomatch h

end Ecma262.Grammar.StatementEarlyAudit

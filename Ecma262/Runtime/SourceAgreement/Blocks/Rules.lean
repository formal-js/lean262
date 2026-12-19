module

public import Ecma262.Runtime.SourceAgreement.Blocks.Contract

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar Sequence

private theorem one (row : Row c e [.call nt args] w ns) :
    ∃ n, ns = [n] ∧ Contract nt (bindArgs c e args) w n := by
  cases row with
  | unused => contradiction
  | call result next =>
    cases next
    exact ⟨_,rfl,result⟩

private theorem two (row : Row c e [.call nt args,.call nextNt more] w ns) :
    ∃ x y p q, ns = [x,y] ∧ w = q ++ p ∧ Contract nt (bindArgs c e args) p x ∧
      Contract nextNt (bindArgs c e more) q y := by
  cases row with
  | unused => contradiction
  | call result next =>
    obtain ⟨y,rfl,h⟩ := one next
    exact ⟨_,_,_,_,rfl,rfl,result,h⟩

private theorem statement (mem : r ∈ productions c .Statement)
    (row : Row c (mode a) r.rhs w ns) : Term w (branch .Statement a ns)
      (fun x => branch .Statement a [x.render a]) := by
  change r ∈ rulesStatement at mem
  simp only [rulesStatement,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    obtain ⟨n,rfl,h⟩ := one row
  all_goals try exact False.elim (h.allowed (.inl (by decide)))
  · obtain ⟨x,rfl,rfl⟩ := h.meaning (by decide) a (pass c a)
    exact ⟨.block x,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h.meaning (by decide) false (inactive c _)
    exact ⟨.semi,rfl,rfl⟩
  · exact False.elim (h.allowed (.inr rfl))

private theorem block (mem : r ∈ productions c .Block)
    (row : Row c (mode a) r.rhs w ns) : Meaning w (branch .Block a ns) a .Block := by
  change r ∈ rulesBlock at mem
  rw [rulesBlock,List.mem_singleton] at mem
  subst r
  cases row with
  | unused => contradiction
  | word next =>
    cases next with
    | unused => contradiction
    | skip more =>
      cases more with
      | unused => contradiction
      | word done =>
        cases done
        exact ⟨.nil,rfl,rfl⟩
    | take more =>
      cases more with
      | unused => contradiction
      | call result close =>
        cases close with
        | unused => contradiction
        | word done =>
          cases done
          obtain ⟨x,rfl,_,sub⟩ := result.meaning (by decide) a (pass c a)
          refine ⟨x,rfl,?_⟩
          rw [sub]
          rfl

private theorem lists (mem : r ∈ productions c .StatementList)
    (row : Row c (mode a) r.rhs w ns) : Series w (branch .StatementList a ns) false a := by
  change r ∈ rulesStatementList at mem
  simp only [rulesStatementList,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨n,rfl,h⟩ := one row
    exact singleton_list (h.meaning (by decide) a (pass c a))
  · obtain ⟨x,y,p,q,rfl,rfl,l,r⟩ := two row
    exact longer_list (l.meaning (by decide) a (pass c a)) (r.meaning (by decide) a (pass c a))

private theorem moduleLists (mem : r ∈ productions c .ModuleItemList)
    (row : Row c e r.rhs w ns) : Series w (.production .ModuleItemList [] ns) true true := by
  change r ∈ rulesModuleItemList at mem
  simp only [rulesModuleItemList,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨n,rfl,h⟩ := one row
    exact singleton_list (h.meaning (by decide) false (inactive c _))
  · obtain ⟨x,y,p,q,rfl,rfl,l,r⟩ := two row
    exact longer_list (l.meaning (by decide) false (inactive c _))
      (r.meaning (by decide) false (inactive c _))


private theorem optional (row : Row c e [.opt (.call nt [])] w ns) :
    (w = [] ∧ ns = []) ∨ ∃ n, ns = [n] ∧ Contract nt (mode false) w n := by
  cases row with
  | unused => contradiction
  | skip next => cases next;exact .inl ⟨rfl,rfl⟩
  | take next =>
    have h := one next
    rw [inactive] at h
    exact .inr h

theorem rule (mem : r ∈ productions c nt)
    (row : Row c (expected nt a) r.rhs w ns) (member : nt ∈ relevant) :
    Meaning w (.production nt (parameters (expected nt a)) ns) a nt := by
  simp only [relevant,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change r ∈ rulesEmptyStatement at mem
    rw [rulesEmptyStatement,List.mem_singleton] at mem
    subst r
    cases row with
    | unused => contradiction
    | word next => cases next; exact ⟨rfl,rfl⟩
  · change Meaning w (.production .Block (parameters (mode a)) ns) a .Block
    rw [active]
    exact block mem row
  · change r ∈ rulesBlockStatement at mem
    rw [rulesBlockStatement,List.mem_singleton] at mem
    subst r
    obtain ⟨_,rfl,h⟩ := one row
    obtain ⟨x,rfl,rfl⟩ := h.meaning (by decide) a (pass c a)
    refine ⟨x,rfl,?_⟩
    change Shape.production .BlockStatement (parameters (mode a)) _ = _
    rw [active];rfl
  · change Meaning w (.production .Statement (parameters (mode a)) ns) a .Statement
    rw [active]; exact statement mem row
  · change r ∈ rulesStatementListItem at mem
    simp only [rulesStatementListItem,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> obtain ⟨n,rfl,h⟩ := one row
    · obtain ⟨x,rfl,rfl⟩ := h.meaning (by decide) a (pass c a)
      refine ⟨x,rfl,?_⟩
      change Shape.production .StatementListItem (parameters (mode a)) _ = _
      rw [active];rfl
    · exact False.elim (h.allowed (.inl (by decide)))
  · change Meaning w (.production .StatementList (parameters (mode a)) ns) a .StatementList
    rw [active]; exact lists mem row
  · change r ∈ rulesModuleItem at mem
    simp only [rulesModuleItem,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> obtain ⟨n,rfl,h⟩ := one row
    · exact False.elim (h.allowed (.inl (by decide)))
    · exact False.elim (h.allowed (.inl (by decide)))
    · obtain ⟨x,rfl,rfl⟩ := h.meaning (by decide) true (initial c _ true)
      exact ⟨x,rfl,rfl⟩
  · exact moduleLists mem row
  · change r ∈ rulesScriptBody at mem
    rw [rulesScriptBody,List.mem_singleton] at mem
    subst r
    obtain ⟨n,rfl,h⟩ := one row
    obtain ⟨x,rfl,nonempty,s⟩ := h.meaning (by decide) false (initial c _ false)
    refine ⟨x,rfl,nonempty,?_⟩
    rw [s];rfl
  · change r ∈ rulesModuleBody at mem
    rw [rulesModuleBody,List.mem_singleton] at mem
    subst r
    obtain ⟨n,rfl,h⟩ := one row
    obtain ⟨x,rfl,nonempty,s⟩ := h.meaning (by decide) false (inactive c _)
    refine ⟨x,rfl,nonempty,?_⟩
    rw [s];rfl
  · change r ∈ rulesScript at mem
    rw [rulesScript,List.mem_singleton] at mem
    subst r
    rcases optional row with ⟨rfl,rfl⟩|⟨n,rfl,h⟩
    · exact ⟨.nil,rfl,rfl⟩
    obtain ⟨x,rfl,nonempty,rfl⟩ := h.meaning (by decide) false rfl
    refine ⟨x,rfl,?_⟩
    rw [contents_eq nonempty];rfl
  · change r ∈ rulesModule at mem
    rw [rulesModule,List.mem_singleton] at mem
    subst r
    rcases optional row with ⟨rfl,rfl⟩|⟨n,rfl,h⟩
    · exact ⟨.nil,rfl,rfl⟩
    obtain ⟨x,rfl,nonempty,rfl⟩ := h.meaning (by decide) false rfl
    refine ⟨x,rfl,?_⟩
    rw [contents_eq nonempty];rfl

end Ecma262.Runtime.SourceAgreement.Blocks

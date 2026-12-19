module

public import Ecma262.Runtime.LoopAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open Grammar

/-- A projection of a generated derivation, including child derivations
which may have been read in front of a nonempty continuation. -/
def Derived (cfg : Config) (nt : NT) (n : Node) : Prop :=
  ∃ r ∈ productions cfg nt, ∃ env part ts rest,
    ∃ d : Derivation cfg (productions cfg) env r.rhs ts rest,
      n = .production nt part env d.forest

section
variable {cfg : Config} {ts rest : Stream} {params : List Argument} {nt : NT} {ρ : Env}
  {n : Node} {r : Rule}

theorem derived_root (d : Parse cfg nt params ts) : Derived cfg nt (root d) := by
  cases d with
  | call rule _ sub _ more => cases more; exact ⟨_,rule,_,_,_,_,sub,rfl⟩

theorem child (part : Stream) (rule : r ∈ productions cfg nt)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts rest) :
    Derived cfg nt (.production nt part ρ d.forest) :=
  ⟨_,rule,_,_,_,_,d,rfl⟩

theorem Derived.symbol (ok : Derived cfg nt n) : n.symbol = some nt := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

def Optional (P : α → Prop) (x : Option α) : Prop := ∀ y, x = some y → P y

private theorem optional {rhs : List Atom} (d : Derivation cfg (productions cfg) ρ
    (.opt (.call nt params) :: rhs) ts rest) :
    ∃ opt next, ∃ tail : Derivation cfg (productions cfg) ρ rhs next rest,
      d.forest = opt.toList ++ tail.forest ∧ Optional (Derived cfg nt) opt := by
  cases d with
  | skip next => exact ⟨none,_,next,rfl,by simp [Optional]⟩
  | take first =>
    cases first with
    | call rule _ sub _ next =>
      exact ⟨some _,_,next,rfl,by rintro _ eq;cases eq; exact child _ rule sub⟩

end

inductive Clause (cfg : Config) : Node → Prop where
  | make (expr : Derived cfg .Expression test) (body : Optional (Derived cfg .StatementList) stmts)
      (keyword : spelling kw = [99,97,115,101]) (colon : spelling sep = [58]) :
      Clause cfg (.production .CaseClause ts ρ (.terminal kw :: test :: .terminal sep :: stmts.toList))

inductive Default (cfg : Config) : Node → Prop where
  | make (body : Optional (Derived cfg .StatementList) stmts)
      (keyword : spelling kw = [100,101,102,97,117,108,116]) (colon : spelling sep = [58]) :
      Default cfg (.production .DefaultClause ts ρ (.terminal kw :: .terminal sep :: stmts.toList))

inductive Chain (cfg : Config) : Node → Prop where
  | first (one : Clause cfg c) : Chain cfg (.production .CaseClauses ts ρ [c])
  | snoc (earlier : Chain cfg prev) (last : Clause cfg c) :
      Chain cfg (.production .CaseClauses ts ρ [prev,c])

inductive Block (cfg : Config) : Node → Prop where
  | simple (before : Optional (Chain cfg) a)
      (left : spelling l = [123]) (right : spelling rgt = [125]) :
      Block cfg (.production .CaseBlock ts ρ (.terminal l :: a.toList ++ [.terminal rgt]))
  | fallback (before : Optional (Chain cfg) a) (middle : Default cfg d)
      (after : Optional (Chain cfg) b)
      (left : spelling l = [123]) (right : spelling rgt = [125]) :
      Block cfg (.production .CaseBlock ts ρ
        (.terminal l :: a.toList ++ d :: b.toList ++ [.terminal rgt]))

inductive Switch (cfg : Config) : Node → Prop where
  | make (expr : Derived cfg .Expression test) (body : Block cfg cases)
      (keyword : spelling kw = [115,119,105,116,99,104])
      (left : spelling lp = [40]) (right : spelling rp = [41]) :
      Switch cfg (.production .SwitchStatement ts ρ
        [.terminal kw,.terminal lp,test,.terminal rp,cases])

variable {cfg : Config} {n : Node}

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem clause_shape (ok : Derived cfg .CaseClause n) : Clause cfg n := by
  obtain ⟨rule,h,_,_,_,_,d,rfl⟩ := ok
  change rule ∈ rulesCaseClause at h
  simp only [rulesCaseClause,List.mem_singleton] at h
  subst rule
  cases d with
  | word kw e =>
    cases e with
    | call rule _ sub _ sep =>
      cases sep with
      | word colon body =>
        obtain ⟨opt,_,tail,eq,good⟩ := optional body
        cases tail
        simp only [Derivation.forest,eq,List.append_nil]
        exact .make (child _ rule sub) good (by simpa [spelling] using kw) (by simpa [spelling] using colon)

theorem default_shape (ok : Derived cfg .DefaultClause n) : Default cfg n := by
  obtain ⟨rule,h,_,_,_,_,d,rfl⟩ := ok
  change rule ∈ rulesDefaultClause at h
  simp only [rulesDefaultClause,List.mem_singleton] at h
  subst rule
  cases d with
  | word kw sep =>
    cases sep with
    | word colon body =>
      obtain ⟨opt,_,tail,eq,good⟩ := optional body
      cases tail
      simp only [Derivation.forest,eq,List.append_nil]
      exact .make good (by simpa [spelling] using kw) (by simpa [spelling] using colon)

theorem chain_shape {n : Node} (ok : Derived cfg .CaseClauses n) : Chain cfg n := by
  obtain ⟨rule,h,_,_,_,_,d,eq⟩ := ok
  rw [eq]
  change rule ∈ rulesCaseClauses at h
  simp only [rulesCaseClauses,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · cases d with
    | call rule _ sub _ tail =>
      cases tail
      exact .first (clause_shape (child _ rule sub))
  cases d with
  | call prev _ chain _ last =>
    cases last with
    | call rule _ sub _ done =>
      cases done
      exact .snoc (chain_shape (child _ prev chain)) (clause_shape (child _ rule sub))
termination_by sizeOf n
decreasing_by rw [eq];simp [Derivation.forest];omega

theorem optional_chain (h : Optional (Derived cfg .CaseClauses) a) : Optional (Chain cfg) a :=
  fun n e => chain_shape (h n e)

theorem block_shape (ok : Derived cfg .CaseBlock n) : Block cfg n := by
  obtain ⟨rule,h,_,_,_,_,d,rfl⟩ := ok
  change rule ∈ rulesCaseBlock at h
  simp only [rulesCaseBlock,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · cases d with
    | word left body =>
      obtain ⟨a,_,tail,eq,as⟩ := optional body
      cases tail with
      | word right done =>
        cases done
        simp only [Derivation.forest,eq]
        exact .simple (optional_chain as)
          (by simpa [spelling] using left) (by simpa [spelling] using right)
  cases d with
  | word left body =>
    obtain ⟨a,_,tail,eq,as⟩ := optional body
    cases tail with
    | call rule _ sub _ next =>
      obtain ⟨b,_,last,eq',bs⟩ := optional next
      cases last with
      | word right done =>
        cases done
        simp only [Derivation.forest,eq,eq']
        simpa only [List.cons_append,List.append_assoc] using
          Block.fallback (optional_chain as) (default_shape (child _ rule sub)) (optional_chain bs)
            (by simpa [spelling] using left) (by simpa [spelling] using right)

theorem switch_shape (ok : Derived cfg .SwitchStatement n) : Switch cfg n := by
  obtain ⟨rule,h,_,_,_,_,d,rfl⟩ := ok
  change rule ∈ rulesSwitchStatement at h
  simp only [rulesSwitchStatement,List.mem_singleton] at h
  subst rule
  cases d with
  | word kw next =>
    cases next with
    | word lp e =>
      cases e with
      | call expr _ test _ next =>
        cases next with
        | word rp b =>
          cases b with
          | call body _ cases _ done =>
            cases done
            exact .make (child _ expr test) (block_shape (child _ body cases))
              (by simpa [spelling] using kw) (by simpa [spelling] using lp)
              (by simpa [spelling] using rp)

theorem switch_parse (d : Parse cfg .SwitchStatement args tokens) : Switch cfg (root d) :=
  switch_shape (derived_root d)

end Ecma262.Runtime.SwitchAudit

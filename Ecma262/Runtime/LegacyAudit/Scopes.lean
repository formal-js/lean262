module

public import Ecma262.Runtime.LegacyAudit.Names
public import Ecma262.Runtime.LegacyAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def Legal (n : Node) := Pass (lexicallyDeclaredNames n)

def Safe (n : Node) :=
  (n.symbol.any outer.contains = false) ∧
    (n.symbol.any carriers.contains = true → Legal n)

theorem safe (e : clear n.symbol = true) : Safe n := by
  unfold clear at e
  unfold Safe
  cases h : n.symbol <;> simp [h] at e ⊢
  simp [e]

private def Cert (s : Declarations.Result) :=
  ∃ v, s = .ok v ∧ ∀ d ∈ v.normal.lexicalSources, Pass (boundNames d)

private def both (s t : Declarations.Result) : Declarations.Result := do return (← s).append (← t)
private def normal (s : Declarations.Result) : Declarations.Result := do return .same (← s).normal

private theorem legal (n : Node) : Legal n ↔ Cert (scopes n) := by
  simp only [Legal,lexicallyDeclaredNames,Cert,namesOf,pass_bind]
  constructor
  · rintro ⟨v,h,w,m,_⟩; exact ⟨v,h,pass_map.mp ⟨w,m⟩⟩
  · rintro ⟨v,h,m⟩
    obtain ⟨w,hw⟩ := pass_map.mpr m
    exact ⟨v,h,w,hw,_,rfl⟩

private theorem split_both {s t : Declarations.Result} : Cert (both s t) ↔ Cert s ∧ Cert t := by
  cases s <;> cases t <;>
    simp [both,Cert,Bind.bind,Except.bind,pure,Except.pure,Scopes.append,Scope.append,or_imp,forall_and]

private theorem split_normal {s : Declarations.Result} : Cert (normal s) ↔ Cert s := by
  cases s <;> simp [normal,Cert,Bind.bind,Except.bind,pure,Except.pure,Scopes.same]

theorem item {ts us vs ws : Grammar.Stream} {ρ σ τ φ : Env} {xs : List Node}
    (ok : Legal (.production .StatementListItem ts ρ [.production .Declaration us σ
      [.production .HoistableDeclaration vs τ [.production .FunctionDeclaration ws φ xs]]])) :
    ∃ id, boundNames (.production .FunctionDeclaration ws φ xs) = .ok [id] := by
  obtain ⟨s,h,all⟩ := (legal _).mp ok
  let d := Node.production .Declaration us σ
    [.production .HoistableDeclaration vs τ [.production .FunctionDeclaration ws φ xs]]
  change Except.ok (ε := ModuleSyntaxError)
    (Scopes.mk (.decl d (.production .FunctionDeclaration ws φ xs))
      {variables := [.production .FunctionDeclaration ws φ xs]}) = .ok s at h
  cases h
  obtain ⟨names,hn⟩ := all d (.head _)
  change boundNames (.production .FunctionDeclaration ws φ xs) = .ok names at hn
  obtain ⟨id,rfl⟩ := singleton rfl hn
  exact ⟨id,hn⟩

private theorem branchBlock1 {ts : Grammar.Stream} {ρ : Env} {a b c : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .StatementList)
    (hc : c.symbol = none)
    : scopes (.production .Block ts ρ [a,b,c]) = normal (scopes b) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals rfl

private theorem branchStatementList0 {ts : Grammar.Stream} {ρ : Env} {a : Node}
    (ha : a.symbol = some .StatementListItem)
    : scopes (.production .StatementList ts ρ [a]) = scopes a := by
  cases a <;> cases ha
  all_goals rfl

private theorem branchStatementList1 {ts : Grammar.Stream} {ρ : Env} {a b : Node}
    (ha : a.symbol = some .StatementList)
    (hb : b.symbol = some .StatementListItem)
    : scopes (.production .StatementList ts ρ [a,b]) = both (scopes a) (scopes b) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals rfl

private theorem branchCaseBlock1 {ts : Grammar.Stream} {ρ : Env} {a b c : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .CaseClauses)
    (hc : c.symbol = none)
    : scopes (.production .CaseBlock ts ρ [a,b,c]) = normal (scopes b) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals rfl

private theorem branchCaseBlock2 {ts : Grammar.Stream} {ρ : Env} {a b c : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .DefaultClause)
    (hc : c.symbol = none)
    : scopes (.production .CaseBlock ts ρ [a,b,c]) = normal (scopes b) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals rfl

private theorem branchCaseBlock3 {ts : Grammar.Stream} {ρ : Env} {a b c d : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .CaseClauses)
    (hc : c.symbol = some .DefaultClause)
    (hd : d.symbol = none)
    : scopes (.production .CaseBlock ts ρ [a,b,c,d]) = normal (both (scopes b) (scopes c)) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals cases d <;> cases hd
  all_goals rfl

private theorem branchCaseBlock4 {ts : Grammar.Stream} {ρ : Env} {a b c d : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .DefaultClause)
    (hc : c.symbol = some .CaseClauses)
    (hd : d.symbol = none)
    : scopes (.production .CaseBlock ts ρ [a,b,c,d]) = normal (both (scopes b) (scopes c)) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals cases d <;> cases hd
  all_goals rfl

private theorem branchCaseBlock5 {ts : Grammar.Stream} {ρ : Env} {a b c d e : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .CaseClauses)
    (hc : c.symbol = some .DefaultClause)
    (hd : d.symbol = some .CaseClauses)
    (he : e.symbol = none)
    : scopes (.production .CaseBlock ts ρ [a,b,c,d,e]) = normal (both (both (scopes b) (scopes c)) (scopes d)) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals cases d <;> cases hd
  all_goals cases e <;> cases he
  all_goals rfl

private theorem branchCaseClauses0 {ts : Grammar.Stream} {ρ : Env} {a : Node}
    (ha : a.symbol = some .CaseClause)
    : scopes (.production .CaseClauses ts ρ [a]) = scopes a := by
  cases a <;> cases ha
  all_goals rfl

private theorem branchCaseClauses1 {ts : Grammar.Stream} {ρ : Env} {a b : Node}
    (ha : a.symbol = some .CaseClauses)
    (hb : b.symbol = some .CaseClause)
    : scopes (.production .CaseClauses ts ρ [a,b]) = both (scopes a) (scopes b) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals rfl

private theorem branchCaseClause1 {ts : Grammar.Stream} {ρ : Env} {a b c d : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = some .Expression)
    (hc : c.symbol = none)
    (hd : d.symbol = some .StatementList)
    : scopes (.production .CaseClause ts ρ [a,b,c,d]) = normal (scopes d) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals cases d <;> cases hd
  all_goals rfl

private theorem branchDefaultClause1 {ts : Grammar.Stream} {ρ : Env} {a b c : Node}
    (ha : a.symbol = none)
    (hb : b.symbol = none)
    (hc : c.symbol = some .StatementList)
    : scopes (.production .DefaultClause ts ρ [a,b,c]) = normal (scopes c) := by
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals cases c <;> cases hc
  all_goals rfl

theorem transfer {nt : NT} {xs : List Node} {ts : Grammar.Stream} {ρ : Env}
    (member : nt ∈ [.Block,.StatementList,.CaseBlock,.CaseClauses,.CaseClause,.DefaultClause])
    (shape : fits nt (xs.map Node.symbol) = true)
    (ok : Legal (.production nt ts ρ xs)) : ∀ x ∈ xs, Safe x := by
  rw [legal] at ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [fits,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_cons,
      List.not_mem_nil,or_false,List.map_eq_cons_iff,List.map_eq_nil_iff] at shape
  · rcases shape with h|h
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,rfl⟩⟩ := h
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,rfl⟩⟩⟩ := h
      rw [branchBlock1 ha hb hc, split_normal] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok⟩,
        safe (by rw [hc]; rfl)⟩
  · rcases shape with h|h
    · obtain ⟨a,_,rfl,ha,rfl⟩ := h
      rw [branchStatementList0 ha] at ok
      simp
      exact ⟨by rw [ha]; rfl,fun _ => (legal _).mpr ok⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,rfl⟩⟩ := h
      rw [branchStatementList1 ha hb, split_both] at ok
      simp
      exact ⟨⟨by rw [ha]; rfl,fun _ => (legal _).mpr ok.1⟩,
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok.2⟩⟩
  · rcases shape with h|h|h|h|h|h
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,rfl⟩⟩ := h
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,rfl⟩⟩⟩ := h
      rw [branchCaseBlock1 ha hb hc, split_normal] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok⟩,
        safe (by rw [hc]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,rfl⟩⟩⟩ := h
      rw [branchCaseBlock2 ha hb hc, split_normal] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok⟩,
        safe (by rw [hc]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,⟨d,_,rfl,hd,rfl⟩⟩⟩⟩ := h
      rw [branchCaseBlock3 ha hb hc hd, split_normal, split_both] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok.1⟩,
        ⟨by rw [hc]; rfl,fun _ => (legal _).mpr ok.2⟩,
        safe (by rw [hd]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,⟨d,_,rfl,hd,rfl⟩⟩⟩⟩ := h
      rw [branchCaseBlock4 ha hb hc hd, split_normal, split_both] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok.1⟩,
        ⟨by rw [hc]; rfl,fun _ => (legal _).mpr ok.2⟩,
        safe (by rw [hd]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,⟨d,_,rfl,hd,⟨e,_,rfl,he,rfl⟩⟩⟩⟩⟩ := h
      rw [branchCaseBlock5 ha hb hc hd he, split_normal, split_both, split_both] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok.1.1⟩,
        ⟨by rw [hc]; rfl,fun _ => (legal _).mpr ok.1.2⟩,
        ⟨by rw [hd]; rfl,fun _ => (legal _).mpr ok.2⟩,
        safe (by rw [he]; rfl)⟩
  · rcases shape with h|h
    · obtain ⟨a,_,rfl,ha,rfl⟩ := h
      rw [branchCaseClauses0 ha] at ok
      simp
      exact ⟨by rw [ha]; rfl,fun _ => (legal _).mpr ok⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,rfl⟩⟩ := h
      rw [branchCaseClauses1 ha hb, split_both] at ok
      simp
      exact ⟨⟨by rw [ha]; rfl,fun _ => (legal _).mpr ok.1⟩,
        ⟨by rw [hb]; rfl,fun _ => (legal _).mpr ok.2⟩⟩
  · rcases shape with h|h
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,rfl⟩⟩⟩ := h
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl),
        safe (by rw [hc]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,⟨d,_,rfl,hd,rfl⟩⟩⟩⟩ := h
      rw [branchCaseClause1 ha hb hc hd, split_normal] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl),
        safe (by rw [hc]; rfl),
        ⟨by rw [hd]; rfl,fun _ => (legal _).mpr ok⟩⟩
  · rcases shape with h|h
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,rfl⟩⟩ := h
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl)⟩
    · obtain ⟨a,_,rfl,ha,⟨b,_,rfl,hb,⟨c,_,rfl,hc,rfl⟩⟩⟩ := h
      rw [branchDefaultClause1 ha hb hc, split_normal] at ok
      simp
      exact ⟨safe (by rw [ha]; rfl),
        safe (by rw [hb]; rfl),
        ⟨by rw [hc]; rfl,fun _ => (legal _).mpr ok⟩⟩

end Ecma262.Runtime.LegacyAudit

module

public import Ecma262.Runtime.StatementAudit.Layout

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar Declarations ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path : List Nat}
  {x y n : Node} {vs : List Node}

def varKinds : List NT :=
  [.BlockStatement,.VariableStatement,.IfStatement,.WithStatement,.TryStatement,
   .SwitchStatement,.DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement,
   .IterationStatement,.BreakableStatement,.Statement,.StatementListItem]

def namesOnly (x : Node) (vs : List Node) :=
  scopes x = .ok (.same {variables := vs})

private theorem wrapNames (m : nt ∈ wrappers) (edge : Edge c nt ρ k σ)
    (kind : k ∈ varKinds) (child : namesOnly (.production k us σ xs) vs) :
    nt ∈ varKinds ∧ namesOnly (.production nt ts ρ [.production k us σ xs]) vs := by
  obtain ⟨r,member,args,eq,_⟩ := edge
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · change _ ∈ rulesStatementListItem at member
    simp only [rulesStatementListItem,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> cases eq <;> first | contradiction | exact ⟨by decide,child⟩
  · change _ ∈ rulesStatement at member
    simp only [rulesStatement,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases eq
    all_goals try contradiction
    all_goals
      refine ⟨by decide,?_⟩
      unfold namesOnly at *
      change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
      rw [child]; rfl
  · change _ ∈ rulesDeclaration at member
    simp only [rulesDeclaration,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> cases eq <;> contradiction
  · change _ ∈ rulesHoistableDeclaration at member
    simp only [rulesHoistableDeclaration,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> cases eq <;> contradiction
  · change _ ∈ rulesBreakableStatement at member
    simp only [rulesBreakableStatement,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> cases eq <;> exact ⟨by decide,child⟩
  · change _ ∈ rulesIterationStatement at member
    simp only [rulesIterationStatement,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> cases eq <;> exact ⟨by decide,child⟩

theorem Focus.vars (p : Focus c nt x path tail s) (tag : s.tree.symbol = some k)
    (kind : k ∈ varKinds) (leaf : namesOnly s.tree vs) : nt ∈ varKinds ∧ namesOnly x vs := by
  induction p with
  | leaf => cases tag; exact ⟨kind,leaf⟩
  | next m edge _ ih =>
    obtain ⟨a,b⟩ := ih tag leaf
    exact wrapNames m edge a b

theorem Request.vars (req : Request r n y s k) (kind : k ∈ varKinds)
    (leaf : namesOnly s.tree vs) : namesOnly y vs := by
  obtain ⟨_,_,_,_,_,_,_,_,focus⟩ := req.direct
  exact (focus.vars req.tag kind leaf).2

theorem Request.of_vars (req : Request r n y s k) (kind : k ∈ varKinds)
    (leaf : namesOnly s.tree vs) (part : ScriptBody)
    (translation : compile r opts s.tree s.path cfg false = .ok (.body part))
    (eq : namesOf vs = .ok (part.variables.flatMap IR.VarDecl.names))
    (noLex : part.lexical = []) (br : part.freeBreak = false) (ct : part.freeContinue = false)
    (u : part.usingDecl = false) : Local r opts cfg y s := by
  refine ⟨part,by rw [req.noTail,translation],⟨_,req.vars kind leaf,?_,?_⟩,br,ct,u⟩
  · simp only [lexical,List.flatMap_cons,List.flatMap_nil,noLex];rfl
  · simpa only [variables,List.flatMap_cons,List.flatMap_nil,List.append_nil,Scopes.same] using eq

end Ecma262.Runtime.StatementAudit

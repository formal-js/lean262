module

public import Ecma262.Runtime.StatementAudit.SiteInfo
public import Ecma262.Runtime.StatementAudit.Hoistable.Identifier

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode Declarations LegacyAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def kinds := [NT.FunctionDeclaration,.AsyncFunctionDeclaration,.GeneratorDeclaration,.AsyncGeneratorDeclaration]

variable {c : Config} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {k nt : NT}
  {s : Site} {x y n : Node} {path : List Nat} {xs : List Node} {r : Realm}

private def allowed (nt : NT) (r : Rule) : Bool :=
  match r.rhs with
  | [.call child args] =>
    (!kinds.contains child || (nt == .HoistableDeclaration && args == [.pass .Yield,.pass .Await,.pass .Default])) &&
    (child != .HoistableDeclaration || (nt == .Declaration && args == [.pass .Yield,.pass .Await,.off .Default])) &&
    (child != .Declaration || nt == .StatementListItem) && child != .StatementListItem
  | _ => false

private theorem parents (m : nt ∈ wrappers) (edge : Edge c nt ρ k σ) :
    (k ∈ kinds → nt = .HoistableDeclaration ∧ σ .Default = ρ .Default) ∧
    (k = .HoistableDeclaration → nt = .Declaration ∧ σ .Default = false) ∧
    (k = .Declaration → nt = .StatementListItem) ∧ k ≠ .StatementListItem := by
  have table : (productions c nt).all (allowed nt) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,mem,args,eq,rfl,_⟩ := edge
  have valid := List.all_eq_true.mp table row mem
  simp [allowed,eq] at valid
  refine ⟨?_,?_,fun h => valid.1.2.resolve_left (by simp [h]),valid.2⟩
  · intro h
    obtain ⟨a,rfl⟩ := valid.1.1.1.resolve_left (by simp [h])
    exact ⟨a,rfl⟩
  · intro h
    obtain ⟨a,rfl⟩ := valid.1.1.2.resolve_left (by simp [h])
    exact ⟨a,rfl⟩

def hoist (ts : Grammar.Stream) (ρ : Env) (x : Node) := Node.production .HoistableDeclaration ts ρ [x]
def decl (ts : Grammar.Stream) (ρ : Env) (x : Node) := Node.production .Declaration ts ρ [x]
def item (ts : Grammar.Stream) (ρ : Env) (x : Node) := Node.production .StatementListItem ts ρ [x]

private inductive Chain (k : NT) (ρ : Env) (x : Node) : NT → Node → Prop
  | leaf : Chain k ρ x k x
  | h (pass : ρ .Default = eps .Default) : Chain k ρ x .HoistableDeclaration (hoist tu eps x)
  | d (off : ρ .Default = false) : Chain k ρ x .Declaration (decl vsrc xi (hoist tu eps x))
  | i (off : ρ .Default = false) : Chain k ρ x .StatementListItem (item tt φ (decl vsrc xi (hoist tu eps x)))

private theorem chain (focus : Focus c nt x path tail s) (m : k ∈ kinds)
    (leaf : s.tree = .production k ts ρ xs) : Chain k ρ (.production k ts ρ xs) nt x := by
  induction focus with
  | leaf => cases leaf; exact .leaf
  | next w edge _ ih =>
    have parent := parents w edge
    cases ih leaf with
    | leaf => cases (parent.1 m).1; exact .h (parent.1 m).2
    | h pass => cases (parent.2.1 rfl).1; exact .d (pass.trans (parent.2.1 rfl).2)
    | d off => cases parent.2.2.1 rfl; exact .i off
    | i => exact False.elim (parent.2.2.2 rfl)

theorem not_statement (focus : Focus c .Statement x path tail s) (m : k ∈ kinds)
    (leaf : s.tree = .production k ts ρ xs) : False := by
  cases chain focus m leaf
  exact (by decide : NT.Statement ∉ kinds) m

def Item (y x : Node) := ∃ ts ρ us σ vs τ, y = item ts ρ (decl us σ (hoist vs τ x))

theorem located (req : Request r n y s k) (m : k ∈ kinds)
    (leaf : s.tree = .production k ts ρ xs) : Item y s.tree ∧ ρ .Default = false := by
  obtain ⟨_,_,_,_,_,_,_,_,f⟩ := req.direct
  rw [leaf]
  cases chain f m leaf with
  | leaf => contradiction
  | i off => exact ⟨⟨_,_,_,_,_,_,rfl⟩,off⟩

private def Vars (x : Node) := ∃ v, scopes x = .ok v ∧ ∀ d ∈ v.top.variables, Pass (boundNames d)

private theorem start (ok : checkScope (inner us σ (.production .StatementList ts ρ xs)) = .ok ()) :
    Vars (.production .StatementList ts ρ xs) := by
  have pass : Pass (checkScope (inner us σ (.production .StatementList ts ρ xs))) := ⟨_,ok⟩
  unfold checkScope at pass
  obtain ⟨_,_,more⟩ := pass_bind.mp pass
  obtain ⟨_,vars,_⟩ := pass_bind.mp more
  have done' : Pass (varDeclaredNames (inner us σ (.production .StatementList ts ρ xs))) := ⟨_,vars⟩
  unfold varDeclaredNames at done'
  obtain ⟨v,h,w⟩ := pass_bind.mp done'
  change (do return Scopes.same (← scopes (.production .StatementList ts ρ xs)).top : Declarations.Result) = _ at h
  cases hv : scopes (.production .StatementList ts ρ xs) <;> rw [hv] at h <;> try contradiction
  cases h
  unfold namesOf at w
  obtain ⟨_,names,_⟩ := pass_bind.mp w
  exact ⟨_,hv,pass_map.mp ⟨_,names⟩⟩

private theorem split_vars (left : Items c ev x)
    (right : StatementAudit.Chain c ev .StatementListItem y)
    (p : Vars (.production .StatementList ts ρ [x,y])) : Vars x ∧ Vars y := by
  obtain ⟨v,h,m⟩ := p
  have form : scopes (.production .StatementList ts ρ [x,y]) =
      (do return (← scopes x).append (← scopes y)) := by cases left <;> cases right <;> rfl
  rw [form] at h
  cases a : scopes x <;> rw [a] at h <;> try contradiction
  cases b : scopes y <;> rw [b] at h <;> try contradiction
  cases h
  exact ⟨⟨_,a,fun _ mem => m _ (List.mem_append_left _ mem)⟩,
    ⟨_,b,fun _ mem => m _ (List.mem_append_right _ mem)⟩⟩

private theorem down (d : Direct x path y pos) (form : Items c ev x) (ok : Vars x) : Vars y := by
  induction d with
  | first => cases form with | first a => cases a <;> exact ok
  | prior _ ih => cases form with | more l a => exact ih l (split_vars l a ok).1
  | last => cases form with | more l a => exact (split_vars l a ok).2

private theorem top (h : Item y (.production k ts ρ xs)) (m : k ∈ kinds) :
    ∃ v, scopes y = .ok v ∧ v.top.lexicalSources = [] ∧
      v.top.variables = [.production k ts ρ xs] := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,rfl,rfl⟩

theorem direct_vars (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) :
    ∃ v, scopes y = .ok v ∧ ∀ d ∈ v.top.variables, Pass (boundNames d) := by
  obtain ⟨_,_,_,_,body,_,rfl,d,_⟩ := req.direct
  have sc := script_scope ok
  cases source ok.parsed with
  | body form =>
    have init : Vars body := by cases form <;> exact start sc
    exact down d form init

theorem name_pass (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (m : k ∈ kinds) : Pass (boundNames s.tree) := by
  obtain ⟨_,_,_,leaf⟩ := req.production
  have a := (located req m leaf).1
  rw [leaf] at a ⊢
  obtain ⟨v,h,_,eq⟩ := top a m
  obtain ⟨w,hw,done'⟩ := direct_vars ok req
  rw [h] at hw; cases hw
  exact done' _ (by rw [eq]; exact .head _)

theorem matched {id : JSString} (h : Item y (.production k ts ρ xs)) (m : k ∈ kinds)
    (bound : boundNames (.production k ts ρ xs) = .ok [id]) (p : ScriptBody)
    (lex : p.lexical = []) (vars : p.variables.flatMap IR.VarDecl.names = [id]) : Matches y [p] := by
  obtain ⟨v,hv,left,right⟩ := top h m
  refine ⟨v,hv,?_,?_⟩
  · rw [left]; simp [lexical,lex]; rfl
  · rw [right]; simp only [variables,List.flatMap_cons,List.flatMap_nil,List.append_nil,vars,
      namesOf,List.mapM_cons,List.mapM_nil,bound]; rfl

end Ecma262.Runtime.StatementAudit.Hoistable

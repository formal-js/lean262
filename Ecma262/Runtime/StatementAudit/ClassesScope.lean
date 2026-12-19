module

public import Ecma262.Runtime.StatementAudit.Layout
public import Ecma262.Runtime.StatementAudit.Hoistable.Identifier
public import Ecma262.Runtime.ClassAudit.Build

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax SourceCode Declarations LegacyAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node}
    {s : Site} {nt k : NT} {ts us : Stream} {ρ σ : Env} {xs : List Node}
    {path : List Nat}

private def allowed (nt : NT) (rule : Rule) : Bool :=
  match rule.rhs with
  | [.call child args] =>
    (child != .ClassDeclaration ||
      (nt == .Declaration && args == [.pass .Yield,.pass .Await,.off .Default])) &&
    (child != .Declaration || nt == .StatementListItem) && child != .StatementListItem
  | _ => false

private theorem parents (w : nt ∈ wrappers) (edge : Edge c nt ρ k σ) :
    (k = .ClassDeclaration → nt = .Declaration ∧ σ .Default = false) ∧
    (k = .Declaration → nt = .StatementListItem) ∧ k ≠ .StatementListItem := by
  have table : (productions c nt).all (allowed nt) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,mem,args,eq,rfl,_⟩ := edge
  have valid := List.all_eq_true.mp table row mem
  simp [allowed,eq] at valid
  refine ⟨?_,fun h => valid.1.2.resolve_left (by simp [h]),valid.2⟩
  intro h
  obtain ⟨a,rfl⟩ := valid.1.1.resolve_left (by simp [h])
  exact ⟨a,rfl⟩

def decl (ts : Stream) (ρ : Env) (x : Node) := Node.production .Declaration ts ρ [x]
def item (ts : Stream) (ρ : Env) (x : Node) := Node.production .StatementListItem ts ρ [x]

private inductive Chain (ρ : Env) (x : Node) : NT → Node → Prop
  | leaf : Chain ρ x .ClassDeclaration x
  | d (off : ρ .Default = false) : Chain ρ x .Declaration (decl vs xi x)
  | i (off : ρ .Default = false) : Chain ρ x .StatementListItem (item tu τ (decl vs xi x))

private theorem chain (focus : Focus c nt x path tail s)
    (leaf : s.tree = .production .ClassDeclaration ts ρ xs) :
    Chain ρ (.production .ClassDeclaration ts ρ xs) nt x := by
  induction focus with
  | leaf => cases leaf; exact .leaf
  | next w edge _ ih =>
    have parent := parents w edge
    cases ih leaf with
    | leaf => cases (parent.1 rfl).1; exact .d (parent.1 rfl).2
    | d off => cases parent.2.1 rfl; exact .i off
    | i => exact False.elim (parent.2.2 rfl)

def Item (y x : Node) := ∃ ts ρ us σ, y = item ts ρ (decl us σ x)

/-- A direct script class always has Default disabled. The anonymous
class declaration production is available only for default exports. -/
theorem located (req : Request r n y s .ClassDeclaration)
    (leaf : s.tree = .production .ClassDeclaration ts ρ xs) :
    Item y s.tree ∧ ρ .Default = false := by
  obtain ⟨_,_,_,_,_,_,_,_,f⟩ := req.direct
  rw [leaf]
  cases chain f leaf with
  | i off => exact ⟨⟨_,_,_,_,rfl⟩,off⟩

def Lexical (x : Node) := ∃ v, scopes x = .ok v ∧ ∀ d ∈ v.top.lexicalSources, Pass (boundNames d)

private theorem start (ok : checkScope (inner us σ (.production .StatementList ts ρ xs)) = .ok ()) :
    Lexical (.production .StatementList ts ρ xs) := by
  have pass : Pass (checkScope (inner us σ (.production .StatementList ts ρ xs))) := ⟨_,ok⟩
  unfold checkScope at pass
  obtain ⟨_,names,_⟩ := pass_bind.mp pass
  have good : Pass (lexicallyDeclaredNames (inner us σ (.production .StatementList ts ρ xs))) := ⟨_,names⟩
  unfold lexicallyDeclaredNames at good
  obtain ⟨v,h,w⟩ := pass_bind.mp good
  change (do return Scopes.same (← scopes (.production .StatementList ts ρ xs)).top : Declarations.Result) = _ at h
  cases hv : scopes (.production .StatementList ts ρ xs) <;> rw [hv] at h <;> try contradiction
  cases h
  unfold namesOf at w
  obtain ⟨_,all,_⟩ := pass_bind.mp w
  exact ⟨_,hv,pass_map.mp ⟨_,all⟩⟩

private theorem split_lexical (left : Items c ev x)
    (right : StatementAudit.Chain c ev .StatementListItem y)
    (p : Lexical (.production .StatementList ts ρ [x,y])) : Lexical x ∧ Lexical y := by
  obtain ⟨v,h,m⟩ := p
  have form : scopes (.production .StatementList ts ρ [x,y]) =
      (do return (← scopes x).append (← scopes y)) := by cases left <;> cases right <;> rfl
  rw [form] at h
  cases a : scopes x <;> rw [a] at h <;> try contradiction
  cases b : scopes y <;> rw [b] at h <;> try contradiction
  cases h
  exact ⟨⟨_,a,fun _ mem => m _ (List.mem_append_left _ mem)⟩,
    ⟨_,b,fun _ mem => m _ (List.mem_append_right _ mem)⟩⟩

private theorem down (d : Direct x path y pos) (form : Items c ev x) (ok : Lexical x) : Lexical y := by
  induction d with
  | first => cases form with | first a => cases a <;> exact ok
  | prior _ ih => cases form with | more l a => exact ih l (split_lexical l a ok).1
  | last => cases form with | more l a => exact (split_lexical l a ok).2

theorem lexical_pass (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) : Lexical y := by
  obtain ⟨_,_,_,_,body,_,rfl,d,_⟩ := req.direct
  have sc := script_scope ok
  cases source ok.parsed with
  | body form =>
    have init : Lexical body := by cases form <;> exact start sc
    exact down d form init

theorem bound (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration) : Pass (boundNames s.tree) := by
  obtain ⟨_,_,_,leaf⟩ := req.production
  obtain ⟨⟨_,_,us,σ,rfl⟩,_⟩ := located req leaf
  obtain ⟨v,h,m⟩ := lexical_pass ok req
  rw [leaf] at h ⊢
  change Except.ok _ = _ at h
  cases h
  exact m (decl us σ (.production .ClassDeclaration _ _ _)) (.head _)

theorem matched {id : JSString} (shape : Item y (.production .ClassDeclaration ts ρ xs))
    (name : boundNames (.production .ClassDeclaration ts ρ xs) = .ok [id])
    (p : ScriptBody) (lex : p.lexical = [⟨id,false⟩]) (vars : p.variables = []) :
    Matches y [p] := by
  obtain ⟨_,_,us,σ,rfl⟩ := shape
  have names : boundNames (decl us σ (.production .ClassDeclaration ts ρ xs)) = .ok [id] := name
  refine ⟨⟨.decl (decl us σ (.production .ClassDeclaration ts ρ xs)) (.production .ClassDeclaration ts ρ xs),
    .decl (decl us σ (.production .ClassDeclaration ts ρ xs)) (decl us σ (.production .ClassDeclaration ts ρ xs))⟩,rfl,?_,?_⟩
  · change namesOf [decl us σ (.production .ClassDeclaration ts ρ xs)] = _
    simp only [lexical,lex,List.flatMap_cons,namesOf,List.mapM_cons,List.mapM_nil,names];rfl
  · simp only [variables,vars,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl

end Ecma262.Runtime.StatementAudit.Classes

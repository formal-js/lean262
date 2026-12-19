module

public import Ecma262.Runtime.StatementAudit.Action

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path atItem : List Nat}
  {x y n : Node}

theorem ImmediatePath.matches (p : ImmediatePath k ts ρ xs .StatementListItem y)
    (m : k ∈ simpleKinds) (a : IR.Stmt) : Matches y [plain a] := by
  cases p with
  | base => contradiction
  | item =>
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      exact ⟨.same {},rfl,rfl,rfl⟩

theorem simple_local (p : Focus c .StatementListItem y atItem false s)
    (h : Origin c s.tree) (sym : s.tree.symbol = some k) (kind : k ∈ simpleKinds)
    (ready : ChildrenReady r opts cfg s.tree.children s.path) :
    Local r opts cfg y s := by
  have tail := p.not_tail rfl
  obtain ⟨xs,ts,ρ,leaf⟩ : ∃ xs ts ρ, s.tree = .production k ts ρ xs := by
    obtain ⟨_,_,_,raw,step,eq⟩ := h
    cases raw
    rw [eq] at sym ⊢
    cases step <;> cases sym <;> exact ⟨_,_,_,rfl⟩
  have target := p.immediatePath (List.mem_append_left _ kind) leaf
  rw [leaf] at h ready
  obtain ⟨a,op⟩ := (h.simple kind).action ready
  exact ⟨plain a,by rw [leaf,tail]; exact op.compiled,target.matches kind a,rfl,rfl,rfl⟩

/-- The remaining work inside a direct statement is confined to its
expression child for an expression statement or throw. There is no
translation hypothesis for an empty statement or a debugger statement. -/
def Need (r : Realm) (opts : Options) (cfg : Config) (y : Node) (s : Site) (k : NT) : Prop :=
  if k ∈ simpleKinds then ChildrenReady r opts cfg s.tree.children s.path
  else Local r opts cfg y s

def Remaining (r : Realm) (opts : Options) (n : Node) : Prop :=
  ∀ ts us ρ σ x, n = tree ts us ρ σ x → ∀ y atItem s, Direct x [0,0] y atItem →
    Focus (base r) .StatementListItem y atItem false s →
    ∀ k ∈ leaves, s.tree.symbol = some k → Need r opts (config r (base r) n) y s k

theorem support (ok : Accepted .script (sourceFeatures r opts) src n)
    (items : Remaining r opts n) : localSupport r opts n := by
  intro ts us ρ σ x eq y pos s d p
  obtain ⟨_,_,_,k,m,h⟩ := p.location
  have need := items _ _ _ _ _ eq y pos s d p k m h
  unfold Need at need
  split at need
  next simple =>
    have parsed : ASI.RefinedText (base r) .Script [] src n := ok.parsed
    rw [eq] at parsed
    exact simple_local p (d.origin p parsed) h simple need
  next => exact need

end Ecma262.Runtime.StatementAudit

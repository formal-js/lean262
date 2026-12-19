module

public import Ecma262.Runtime.StatementAudit.Jumps

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path atItem : List Nat}
  {x y n : Node}

theorem Origin.no_return (origin : Origin c x) : x.symbol ≠ some .ReturnStatement := by
  obtain ⟨_,_,_,raw,step,rfl⟩ := origin
  cases raw with
  | licensed _ excluded _ =>
    cases step <;> intro eq <;> exact excluded (Option.some.inj eq)

theorem Simple.vacuous (p : Simple k xs) (m : k = .EmptyStatement ∨ k = .DebuggerStatement) :
    ChildrenReady r opts cfg xs path := by
  intro i child found tag
  rcases m with rfl|rfl <;> cases p
  · cases i <;> cases found; contradiction
  · cases i with
    | zero => cases found; contradiction
    | succ i => cases i <;> cases found; contradiction

def pending : List NT := leaves.filter fun k =>
  ![NT.ContinueStatement,.BreakStatement,.ReturnStatement,.EmptyStatement,.DebuggerStatement].contains k

/-- A direct request for translation, at an actual source address,
with the original derivation and refinement available to the proof. -/
structure Request (r : Realm) (n y : Node) (s : Site) (k : NT) : Prop where
  direct : ∃ ts us ρ σ x pos, n = tree ts us ρ σ x ∧ Direct x [0,0] y pos ∧
    Focus (base r) .StatementListItem y pos false s
  original : Origin (base r) s.tree
  tag : s.tree.symbol = some k
  noTail : s.tail = false

def Outstanding (r : Realm) (opts : Options) (n : Node) : Prop :=
  ∀ y s k, Request r n y s k → k ∈ pending → Need r opts (config r (base r) n) y s k

theorem reduced (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Outstanding r opts n) : Remaining r opts n := by
  intro ts us ρ σ x eq y pos s d p k m tag
  subst n
  have origin := d.origin p (src := src) (ts := ts) (us := us) (ρ := ρ) (σ := σ) ok.parsed
  have ⟨cont,br⟩ := no_jumps ok d p tag
  have ret : k ≠ .ReturnStatement := fun eq => origin.no_return (by rw [tag,eq])
  by_cases h : k = .EmptyStatement ∨ k = .DebuggerStatement
  · obtain ⟨_,_,_,leaf⟩ := p.actual tag
    have simple : k ∈ simpleKinds := by rcases h with rfl|rfl <;> decide
    rw [leaf] at origin
    simp only [Need,ite_eq_left simple,leaf]
    exact (origin.simple simple).vacuous h
  · apply ready y s k ⟨⟨_,_,_,_,_,_,rfl,d,p⟩,origin,tag,p.not_tail rfl⟩
    simp [pending,m,cont,br,ret,not_or.mp h |>.1,not_or.mp h |>.2]

theorem translate (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Outstanding r opts n) :
    ∃ body, translatedScript r opts (base r) n = .ok body :=
  translation ok (support ok (reduced ok ready))

end Ecma262.Runtime.StatementAudit

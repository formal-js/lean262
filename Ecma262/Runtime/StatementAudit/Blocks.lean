module

public import Ecma262.Runtime.StatementAudit.BlocksCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {x y n : Node} {s : Site}
    {path : List Nat} {ps : List ScriptBody} {part : ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {k : NT}

def nested (ts : Grammar.Stream) (ρ : Env) (us : Grammar.Stream) (σ : Env)
    (a b : Grammar.Stream) (x : Node) :=
  Node.production .BlockStatement ts ρ [.production .Block us σ [.terminal a,x,.terminal b]]

/-- Inside a focused BlockStatement the list is child 1 of child 0.
Each translation obligation carries the original derivation, source
occurrence, and strict-mode inheritance for that specific inner site. -/
def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (k : NT) :=
  k = .BlockStatement → ∀ ts ρ us σ a b x, s.tree = nested ts ρ us σ a b x →
    ∀ z pos leaf, Direct x (1::0::s.path) z pos →
      Focus (base r) .StatementListItem z pos false leaf →
      Origin (base r) leaf.tree → AnnexC.occurrence n leaf.path.reverse = some leaf.tree →
      Inherit n leaf.path leaf.tree → Part r opts (config r (base r) n) z leaf

theorem innerAt (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (inherited : Inherit n s.path s.tree)
    (leaf : s.tree = nested ts ρ us σ a b x) :
    AnnexC.occurrence n (1::0::s.path).reverse = some x ∧ Inherit n (1::0::s.path) x := by
  constructor
  · rw [leaf] at found
    rw [List.reverse_cons,List.reverse_cons]
    exact occurrence_child (occurrence_child found (i := 0) rfl) rfl
  · intro outer rest
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,inherited,leaf]
    cases outer <;> cases x <;> rfl

theorem each_of_ready (req : Request r n y s .BlockStatement)
    (leaf : s.tree = nested ts ρ us σ a b x) (formed : Items (base r) (Origin (base r)) x)
    (ready : Ready r opts n y s .BlockStatement) :
    Each r opts (config r (base r) n) (base r) x (1::0::s.path) := by
  obtain ⟨loc,mode⟩ := innerAt req.occurrence req.inheritance leaf
  intro z pos site direct focused
  exact ready rfl _ _ _ _ _ _ _ leaf _ _ _ direct focused
    (focused.evidence (direct.generated formed))
    (focused.found (direct.found loc))
    (focused.inherit_mode (direct.inherit_mode mode))

private theorem finish (req : Request r n y s .BlockStatement)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs])
    (compiled : compile r opts (.production .Block us σ xs) (0::s.path) cfg false =
      .ok (.block (result (legacy r cfg) ps) (lex ps)))
    (names : Normal (.production .Block us σ xs) ps) (jumps : Closed ps) :
    Local r opts cfg y s := by
  obtain ⟨_,_,_,_,eq⟩ := req.statement (by decide)
  refine ⟨result (legacy r cfg) ps,?_,?_,jumps.flags.1,jumps.flags.2,rfl⟩
  · rw [leaf,req.noTail]
    exact enclose compiled
  · rw [eq,leaf]
    exact outward names

/-- A direct block imposes obligations only on its own inner list.
All block and script scope checks are consequences of acceptance
and the normal-scope names of those items. -/
theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (tag : k = .BlockStatement) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  subst k
  obtain ⟨_,_,_,leaf,form⟩ := shape req
  cases form with
  | empty =>
    exact finish req leaf (empty (valid ok req leaf) rfl) Normal.empty (by simp [Closed])
  | body formed =>
    obtain ⟨_,ord⟩ := order formed (1::0::s.path) false
    obtain ⟨_,done,names,clean⟩ := assemble ord (each_of_ready req leaf formed ready)
    exact finish req leaf (body (valid ok req leaf) rfl (names.enclose ord) done)
      (names.enclose ord) clean

/-- Translation of a simple statement contributes neither a lexical
declaration nor a var declaration in normal block scope. -/
theorem simple (p : Focus c .StatementListItem y path false s)
    (h : Origin c s.tree) (sym : s.tree.symbol = some k) (kind : k ∈ simpleKinds)
    (ready : ChildrenReady r opts cfg s.tree.children s.path) : Part r opts cfg y s := by
  obtain ⟨_,_,_,leaf⟩ := p.actual sym
  have target := p.immediatePath (List.mem_append_left _ kind) leaf
  rw [leaf] at h ready
  obtain ⟨a,op⟩ := (h.simple kind).action ready
  refine ⟨plain a,by rw [leaf,p.not_tail rfl]; exact op.compiled,?_,rfl,rfl⟩
  cases target with
  | base => contradiction
  | item =>
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> exact ⟨.same {},rfl,rfl,rfl⟩

end Ecma262.Runtime.StatementAudit.Blocks

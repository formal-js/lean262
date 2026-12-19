module

public import Ecma262.Runtime.StatementAudit.Blocks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A source address reached by descending through the direct items
of one or more blocks, stopping at any other statement or declaration. -/
inductive Below (c : Config) (root : Site) : Node → List Nat → Site → Prop
  | first (outer : root.tree = nested ts ρ us σ a b x)
      (d : Direct x (1::0::root.path) y pos)
      (p : Focus c .StatementListItem y pos false s) : Below c root y pos s
  | more (prior : Below c root z prev parent)
      (outer : parent.tree = nested ts ρ us σ a b x)
      (d : Direct x (1::0::parent.path) y pos)
      (p : Focus c .StatementListItem y pos false s) : Below c root y pos s

def Basic (k : NT) := k = .BlockStatement ∨ k = .EmptyStatement ∨ k = .DebuggerStatement

def NestedReady (r : Realm) (opts : Options) (n _y : Node) (root : Site) (k : NT) :=
  k = .BlockStatement → ∀ z pos s tag, Below (base r) root z pos s →
    Focus (base r) .StatementListItem z pos false s →
    Origin (base r) s.tree → AnnexC.occurrence n s.path.reverse = some s.tree →
    Inherit n s.path s.tree → tag ∈ leaves → s.tree.symbol = some tag → ¬Basic tag →
    Part r opts (config r (base r) n) z s

variable {r : Realm} {opts : Options} {cfg c : Config} {x y n z : Node} {s root : Site}
    {path pos : List Nat} {ps : List ScriptBody} {ts us : Grammar.Stream}
    {ρ σ : Env} {xs : List Node} {k : NT}

private theorem smaller (d : Direct x path y pos) : sizeOf y < sizeOf x := by
  induction d <;> simp <;> omega

private theorem finishPart (p : Focus c .StatementListItem y pos false s)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs])
    (compiled : compile r opts (.production .Block us σ xs) (0::s.path) cfg false =
      .ok (.block (result (legacy r cfg) ps) (lex ps)))
    (names : Normal (.production .Block us σ xs) ps) (jumps : Closed ps) :
    Part r opts cfg y s := by
  refine ⟨result (legacy r cfg) ps,?_,?_,jumps.flags.1,jumps.flags.2⟩
  · rw [leaf,p.not_tail rfl]
    exact enclose compiled
  · cases p.immediatePath (by decide) leaf
    exact innerNames names

theorem nestedPart {y : Node} {pos : List Nat} {s : Site} (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : NestedReady r opts n z root .BlockStatement)
    (below : Below (base r) root y pos s) (p : Focus (base r) .StatementListItem y pos false s)
    (origin : Origin (base r) s.tree) (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (mode : Inherit n s.path s.tree) : Part r opts (config r (base r) n) y s := by
  obtain ⟨_,_,_,tag,mem,sym⟩ := p.location
  by_cases h : Basic tag
  · rcases h with rfl|basic
    · obtain ⟨_,_,_,leaf,form⟩ := of_origin origin sym
      cases form with
      | empty =>
        exact finishPart p leaf (empty (validAt ok found mode leaf) rfl) Normal.empty (by simp [Closed])
      | @body list _ _ _ _ formed =>
        have inner : Each r opts (config r (base r) n) (base r) list (1::0::s.path) := by
          intro child index childSite d q
          obtain ⟨listPos,listMode⟩ := innerAt found mode leaf
          exact nestedPart ok ready (.more below leaf d q) q (q.evidence (d.generated formed))
            (q.found (d.found listPos)) (q.inherit_mode (d.inherit_mode listMode))
        obtain ⟨_,ord⟩ := order formed (1::0::s.path) false
        obtain ⟨_,done,names,clean⟩ := assemble ord inner
        exact finishPart p leaf (body (validAt ok found mode leaf) rfl (names.enclose ord) done)
          (names.enclose ord) clean
    · have good : tag ∈ simpleKinds := by rcases basic with rfl|rfl <;> decide
      apply simple p origin sym good
      obtain ⟨_,_,_,eq⟩ := p.actual sym
      rw [eq] at origin ⊢
      exact (origin.simple good).vacuous basic
  · exact ready rfl _ _ _ _ below p origin found mode mem sym h
termination_by sizeOf s.tree
decreasing_by
  have a := smaller d
  have b := Ecma262.Runtime.StatementAudit.Focus.size_le q
  rw [leaf]
  simp
  omega

theorem ready_of_nested (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : NestedReady r opts n y s k) : Ready r opts n y s k := by
  rintro rfl _ _ _ _ _ _ _ eq _ _ _ d p origin found mode
  exact nestedPart ok ready (.first eq d p) p origin found mode

theorem local_of_nested (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (tag : k = .BlockStatement) (ready : NestedReady r opts n y s k) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req tag (ready_of_nested ok ready)

/-- A purely syntactic, decidable test. It inspects all nodes, including
the descendants of each block, with no bound on their nesting depth. -/
def onlyBasic : Node → Bool := Node.fold fun node below =>
  let here := match node.symbol with
    | some nt => !leaves.contains nt ||
      [NT.BlockStatement,.EmptyStatement,.DebuggerStatement].contains nt
    | none => true
  here && below.all id

private theorem belowBasic (h : onlyBasic n) (mem : x ∈ n.children) : onlyBasic x := by
  cases n with
  | terminal => contradiction
  | token | production =>
    unfold onlyBasic at h
    rw [Node.fold,Supplemental.fold_children] at h
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (List.mem_map_of_mem mem)

theorem basic_at (h : onlyBasic n) (whereIs : AnnexC.occurrence n path = some x)
    (tag : x.symbol = some k) (kind : k ∈ leaves) : Basic k := by
  induction path generalizing n with
  | nil =>
    cases whereIs
    unfold onlyBasic at h
    cases x with
    | terminal => contradiction
    | token | production =>
      rw [Node.fold] at h
      have here := (Bool.and_eq_true_iff.mp h).1
      rw [tag] at here
      simp [kind] at here
      exact here
  | cons i rest ih =>
    cases slot : n.children[i]? with
    | none => simp [AnnexC.occurrence,slot] at whereIs
    | some child =>
      simp only [AnnexC.occurrence,slot] at whereIs
      exact ih (belowBasic h (List.mem_of_getElem? slot)) whereIs

theorem supported (ok : Accepted .script (sourceFeatures r opts) src n) (h : onlyBasic n) :
    localSupport r opts n := by
  apply support ok
  apply reduced ok
  intro y site nt req mem
  have kind := (List.mem_filter.mp mem).1
  rcases basic_at h req.occurrence req.tag kind with rfl|rfl|rfl
  · change Local r opts (config r (base r) n) y site
    apply local_of_nested ok req rfl
    intro _ _ _ _ _ _ _ _ found _ m tag no
    exact (no (basic_at h found tag m)).elim
  · exact False.elim ((by decide : NT.EmptyStatement ∉ pending) mem)
  · exact False.elim ((by decide : NT.DebuggerStatement ∉ pending) mem)

/-- Script storage for every accepted nesting of blocks, empty
statements and debugger statements, including inserted semicolons. -/
theorem stored {h : Heap} {id : Nat} (ok : Accepted .script (sourceFeatures r opts) src n)
    (basic : onlyBasic n) (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ h', Runs δ h (parseScript r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,n,host⟩ :=
  StatementAudit.stored ok (supported ok basic) free δ host

end Ecma262.Runtime.StatementAudit.Blocks

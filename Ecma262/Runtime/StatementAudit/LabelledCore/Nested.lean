module

public import Ecma262.Runtime.StatementAudit.LabelledCore.Break

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ScriptSyntax SourceCode LabelAudit LoopAudit Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {c cfg : Config} {n x y z tree idNode body : Node}
    {s : Site} {path start : List Nat} {k j : NT} {ts us vs a b : Grammar.Stream}
    {ρ σ τ : Env} {xs ys : List Node} {src : Source}

variable {root : Site} {pos : List Nat}

def namedBreak : Node → Bool
  | .production .BreakStatement _ _
      [.terminal _,.production .LabelIdentifier ..,.terminal _] => true
  | _ => false

/-- Extend the ordinary block test at direct item boundaries. Nested
braces clear iteration candidates but preserve active break targets. -/
def blockTree : Node → Bool := Node.fold fun x below =>
  match x.symbol with
  | some k =>
    if leaves.contains k && k != .BlockStatement then namedBreak x || Blocks.simpleTree x
    else below.all id
  | none => true

private theorem child (test : blockTree (.production k ts ρ xs) = true)
    (descend : k ∉ leaves ∨ k = .BlockStatement) (mem : x ∈ xs) : blockTree x = true := by
  have skip : (leaves.contains k && k != .BlockStatement) = false := by
    rcases descend with h|rfl <;> simp_all
  unfold blockTree at test
  rw [Node.fold,Supplemental.fold_children] at test
  simp only [Node.symbol,skip,Bool.false_eq_true,ite_false] at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem mem)

private theorem direct (d : Direct x path y pos) (test : blockTree x = true) :
    blockTree y = true := by
  induction d with
  | first => exact child test (by decide) (.head _)
  | prior _ ih => exact ih (child test (by decide) (.head _))
  | last => exact child test (by decide) (.tail _ (.head _))

private theorem focused (p : Focus c j y path tail s) (test : blockTree y = true) :
    blockTree s.tree = true := by
  induction p with
  | leaf => exact test
  | next m _ _ ih =>
    have disjoint : ∀ k ∈ wrappers, k ∉ leaves := by decide
    exact ih (child test (.inl (disjoint _ m)) (.head _))

private theorem inner (test : blockTree (Blocks.nested ts ρ us σ a b x) = true) :
    blockTree x = true :=
  child (child test (by decide) (.head _)) (by decide) (.tail _ (.head _))

private theorem checked (p : Blocks.Below c root y pos s) (test : blockTree root.tree = true) :
    blockTree s.tree = true := by
  induction p with
  | first eq d f =>
    rw [eq] at test
    exact focused f (direct d (inner test))
  | more _ eq d f ih =>
    rw [eq] at ih
    exact focused f (direct d (inner ih))

private theorem alternatives (test : blockTree x = true)
    (sym : x.symbol = some k) (m : k ∈ leaves) (other : ¬Blocks.Basic k) :
    namedBreak x = true ∨ Blocks.Ordinary k x := by
  have nb : k ≠ .BlockStatement := fun eq => other (.inl eq)
  have stop : (leaves.contains k && k != .BlockStatement) = true := by simp [m,nb]
  have h : (namedBreak x || Blocks.simpleTree x) = true := by
    unfold blockTree at test
    cases x with
    | terminal => contradiction
    | token | production =>
      rw [Node.fold] at test
      simp only [sym,stop,ite_true] at test
      exact test
  rcases Bool.or_eq_true_iff.mp h with yes|yes
  · exact .inl yes
  · exact .inr ((Blocks.simple_kind yes sym m).resolve_left nb)

private theorem direct_reached (d : Direct x path y pos) (seen : Reached n s x) :
    Reached n s y := by
  induction d with
  | first =>
    obtain ⟨sc,h,names⟩ := seen
    exact ⟨sc,.step h rfl (.head _),names⟩
  | prior _ ih =>
    obtain ⟨sc,h,names⟩ := seen
    exact ih ⟨sc.clear,.step h rfl (.head _),names⟩
  | last =>
    obtain ⟨sc,h,names⟩ := seen
    exact ⟨sc.clear,.step h rfl (.tail _ (.head _)),names⟩

private theorem step_reached (d : Direct x path y pos)
    (focus : Focus c .StatementListItem y pos false root)
    (seen : Reached n s (Blocks.nested ts ρ us σ a b x))
    (tag : root.tree.symbol = some k) (kind : k ∈ immediate) : Reached n s root.tree := by
  obtain ⟨sc,h,names⟩ := seen
  have list : Reached n s x :=
    ⟨sc,.step (.step h (inner := sc) rfl (.head _)) rfl (.tail _ (.head _)),names⟩
  obtain ⟨outer,item,inside⟩ := direct_reached d list
  obtain ⟨v,w,ns,leaf⟩ := focus.actual tag
  rw [leaf]
  cases focus.immediatePath kind leaf with
  | base => exact ⟨outer,item,inside⟩
  | item =>
    have stmt := Reach.step item (inner := outer) rfl (List.Mem.head _)
    refine ⟨if k == .BlockStatement then outer.clear else outer,
      .step stmt (by simp [LabelAudit.route,Node.symbol,Node.children]) (.head _),?_⟩
    split <;> exact inside

theorem below_reached (p : Blocks.Below c root y pos site) (seen : Reached n s root.tree)
    (tag : site.tree.symbol = some k) (kind : k ∈ immediate) : Reached n s site.tree := by
  induction p generalizing k with
  | first eq d focus =>
    rw [eq] at seen
    exact step_reached d focus seen tag kind
  | more _ eq d focus ih =>
    have up := ih (k := .BlockStatement) (by rw [eq]; rfl) (by decide)
    rw [eq] at up
    exact step_reached d focus up tag kind

/-- Even through nested blocks, every named break compiled by this
case resolves to a label of the surrounding chain. -/
theorem nested_break (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement)
    (seen : Reached n s root.tree) (below : Blocks.Below (base r) root z pos site)
    (focus : Focus (base r) .StatementListItem z pos false site)
    (found : AnnexC.occurrence n site.path.reverse = some site.tree)
    (mode : Inherit n site.path site.tree)
    (jump : namedBreak site.tree = true) :
    ∃ name, InChain s.tree s.path name ∧
      compile r opts site.tree site.path (config r (base r) n) site.tail =
        .ok (.body {code := .break (some name)}) ∧
      Blocks.Normal z [{code := .break (some name)}] := by
  unfold namedBreak at jump
  split at jump <;> try contradiction
  rename_i eq
  have known := below_reached below seen (k := .BreakStatement) (by rw [eq];rfl) (by decide)
  have shape := focus.immediatePath (by decide) eq
  rw [eq] at found mode known ⊢
  obtain ⟨name,value,read⟩ := jump_name ok (path := site.path) ⟨found,mode⟩
  refine ⟨name,known.break_target ok req value,?_,?_⟩
  · rw [focus.not_tail rfl]
    exact break_compile _ read
  · cases shape with
    | item => exact ⟨.same {},rfl,rfl,rfl⟩

theorem nested_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (seen : Reached n s root.tree) (test : blockTree root.tree = true) :
    Blocks.NestedReady r opts n x root .BlockStatement := by
  intro _ z index site nt below focus origin found mode mem tag other
  rcases alternatives (checked below test) tag mem other with jump|ordinary
  · obtain ⟨name,_,code,scopes⟩ := nested_break ok req seen below focus found mode jump
    exact ⟨{code := .break (some name)},code,scopes,rfl,rfl⟩
  · exact Blocks.ordinaryPart ok clean focus origin found mode tag ordinary

end Ecma262.Runtime.StatementAudit.Labelled

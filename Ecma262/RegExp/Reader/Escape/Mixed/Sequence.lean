module

public import Ecma262.RegExp.Reader.Escape.Mixed.Terms
public import Ecma262.RegExp.Reader.Escape.Literal

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar Context

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def sequence (ps : Source) : Shape := ps.foldl (fun s p => .sequence s (operand p)) .empty

theorem sequence_snoc (xs : Source) (p : CodePoint) :
    sequence (xs ++ [p]) = .sequence (sequence xs) (operand p) := by
  rw [sequence,List.foldl_append];rfl

variable {k : Context} {a b : Node} {s t : Shape} {ts : Grammar.Stream}

theorem Represents.next (left : Represents k a s) (right : Represents k b t)
    (ρ : Env) (ts : Grammar.Stream) :
    Represents k (.production .Alternative ts ρ [a,b]) (.sequence s t) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change 0 + [countLeftCapturingParensWithin a,countLeftCapturingParensWithin b].sum = 0
    rw [left.counted,right.counted]; rfl
  · intro path
    change locations a (path ++ [0]) ++ (locations b (path ++ [1]) ++ []) = []
    rw [left.free,right.free];rfl
  · intro root
    change (true && [early k root a,early k root b].all id) = true
    rw [left.valid,right.valid];rfl
  · intro root path
    obtain ⟨x,l,ex⟩ := Option.map_eq_some_iff.mp (left.meaning root (path ++ [0]))
    obtain ⟨y,r,ey⟩ := Option.map_eq_some_iff.mp (right.meaning root (path ++ [1]))
    rw [describe,l]
    simp only [Option.bind_eq_bind,Option.bind,r,← ex,← ey]
    rfl

theorem Represents.single (left : Represents k a s) (nt : NT) (ρ : Env)
    (ts : Grammar.Stream) (kind : nt = .Pattern ∨ nt = .Disjunction) :
    Represents k (.production nt ts ρ [a]) s := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rcases kind with rfl|rfl
    all_goals
      change 0 + [countLeftCapturingParensWithin a].sum = 0
      rw [left.counted];rfl
  · intro path
    rcases kind with rfl|rfl
    all_goals
      change locations a (path ++ [0]) ++ [] = []
      rw [left.free];rfl
  · intro root
    rcases kind with rfl|rfl
    all_goals
      change (true && [early k root a].all id) = true
      rw [left.valid];rfl
  · intro root path
    obtain ⟨x,l,ex⟩ := Option.map_eq_some_iff.mp (left.meaning root (path ++ [0]))
    rcases kind with rfl|rfl <;> rw [describe,l,←ex] <;> rfl

def Alt (k : Context) (xs ps : Source) :=
  ∃ node, Builds k k.env [.call .Alternative pass] xs [node] ∧ Represents k node (sequence ps)

theorem empty_alt (k : Context) : Alt k [] [] := by
  refine ⟨_,wrap [] (.head _) (by decide) empty,?_⟩
  exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem snoc {xs ps ys : Source} {p : CodePoint}
    (a : Alt k xs ps) (b : Term k p ys) : Alt k (xs ++ ys) (ps ++ [p]) := by
  obtain ⟨node,left,l⟩ := a
  obtain ⟨term,right,r⟩ := b
  rw [Alt,sequence_snoc]
  refine ⟨_,?_,l.next r k.env (input (xs ++ ys))⟩
  refine through k .Alternative [node,term] ?_
  refine wrap [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) (by decide) ?_
  rw [k.same]
  exact Builds.plus left right

theorem assemble (f : CodePoint → Source)
    (read : ∀ p, Simple p.val → Term k p (f p)) (ps : Source)
    (h : ∀ p ∈ ps, Simple p.val) : Alt k (ps.flatMap f) ps := by
  suffices aux : ∀ ys, Alt k (ys.flatMap f) ys → Alt k ((ys ++ ps).flatMap f) (ys ++ ps) from
    aux [] (empty_alt k)
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro ys before
    have step := snoc before (read p (h p (.head _)))
    have a : Alt k ((ys ++ [p]).flatMap f) (ys ++ [p]) := by simpa using step
    simpa using ih (fun q mem => h q (.tail _ mem)) (ys ++ [p]) a

theorem at_root {ps xs : Source} (a : Alt k xs ps) :
    ∃ d : Parse k.cfg .Pattern k.flags (input xs), ordered d ∧ Represents k (root d) (sequence ps) := by
  obtain ⟨node,derives,means⟩ := a
  let disj := prod k k.env .Disjunction pass xs [node]
  have disjRead : Single k k.env .Disjunction pass xs [node] := by
    refine wrap [.call .Alternative pass] (.head _) (by decide) ?_
    rw [k.same]
    exact derives
  have result : Single k (fun _ => false) .Pattern k.flags xs [disj] :=
    wrap [.call .Disjunction pass] (.head _) (by decide) disjRead
  obtain ⟨d,ok,tree⟩ := result (Derivation.done (ts := [])) True.intro
  have head {ys} (r : Parse k.cfg .Pattern k.flags ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  rw [← List.append_nil (input xs)]
  refine ⟨d,ok,?_⟩
  have eq := List.singleton_inj.mp ((head d).symm.trans tree)
  rw [eq]
  exact (means.single .Disjunction _ _ (.inr rfl)).single .Pattern _ _ (.inl rfl)

theorem valid {xs} (d : Parse k.cfg .Pattern k.flags xs)
    (a : Represents k (root d) s) : validPattern k.annex (root d) = true := by
  have mode : k.env .UnicodeSetsMode = k.sets := by
    obtain ⟨a,u,v,h⟩ := k
    cases u <;> cases v <;> rfl
  have no : locatedNodes .GroupSpecifier (root d) = [] := a.free []
  have names : validGroupNames (root d) = true := by simp [validGroupNames,namedGroups,no]
  have head : ∃ children, root d = .production .Pattern xs k.env children := by
    cases d with
    | call _ _ _ _ next => cases next; exact ⟨_,rfl⟩
  obtain ⟨children,h⟩ := head
  have checked := a.valid (root d)
  have count := a.counted
  rw [h] at checked count names ⊢
  let node := Node.production .Pattern xs k.env children
  change (if decide (countLeftCapturingParensWithin node < 2^32 - 1) && validGroupNames node then
      node.fold (fun n below => validPatternNode k.annex (k.env .UnicodeSetsMode) node
        (countLeftCapturingParensWithin node) n && below.all id) else false) = true
  rw [count,names,mode]
  exact checked

theorem accepted_alt {xs ps} (a : Alt k xs ps) :
    ∃ node, accepted k.annex k.unicode k.sets true xs node ∧ Represents k node (sequence ps) := by
  obtain ⟨d,o,h⟩ := at_root a
  exact ⟨_,⟨0,d,ordered_recursively _ o,rfl,h.counted.symm,valid d h⟩,h⟩

end Ecma262.RegExp.Reader.Respell.Mixed

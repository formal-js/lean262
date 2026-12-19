module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Terms

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar
open Mixed (locations sequence sequence_snoc Simple chunk)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {a b : Node} {s t : Shape} {ts : Grammar.Stream}

theorem Represents.next (left : Represents a s) (right : Represents b t)
    (ρ : Env) (ts : Grammar.Stream) :
    Represents (.production .Alternative ts ρ [a,b]) (.sequence s t) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 0 + [countLeftCapturingParensWithin a,countLeftCapturingParensWithin b].sum = 0
    rw [left.counted,right.counted]; rfl
  · intro path
    change locations a (path ++ [0]) ++ (locations b (path ++ [1]) ++ []) = []
    rw [left.free,right.free];rfl
  · change (false || [a.contains .GroupName,b.contains .GroupName].any id) = false
    rw [left.unnamed,right.unnamed];rfl
  · intro root
    change (true && [early root a,early root b].all id) = true
    rw [left.valid,right.valid];rfl
  · intro root path
    obtain ⟨x,l,ex⟩ := Option.map_eq_some_iff.mp (left.meaning root (path ++ [0]))
    obtain ⟨y,r,ey⟩ := Option.map_eq_some_iff.mp (right.meaning root (path ++ [1]))
    rw [describe,l]
    simp only [Option.bind_eq_bind,Option.bind,r,← ex,← ey]
    rfl

theorem Represents.single (left : Represents a s) (nt : NT) (ρ : Env)
    (ts : Grammar.Stream) (kind : nt = .Pattern ∨ nt = .Disjunction) :
    Represents (.production nt ts ρ [a]) s := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases kind with rfl|rfl
    all_goals
      change 0 + [countLeftCapturingParensWithin a].sum = 0
      rw [left.counted];rfl
  · intro path
    rcases kind with rfl|rfl
    all_goals
      change locations a (path ++ [0]) ++ [] = []
      rw [left.free];rfl
  · rcases kind with rfl|rfl
    all_goals
      change (false || [a.contains .GroupName].any id) = false
      rw [left.unnamed];rfl
  · intro root
    rcases kind with rfl|rfl
    all_goals
      change (true && [early root a].all id) = true
      rw [left.valid];rfl
  · intro root path
    obtain ⟨x,l,ex⟩ := Option.map_eq_some_iff.mp (left.meaning root (path ++ [0]))
    rcases kind with rfl|rfl <;> rw [describe,l,←ex] <;> rfl

def Alt (xs ps : Source) :=
  ∃ node, Builds [.call .Alternative pass] xs [node] ∧ Represents node (sequence ps)

theorem empty_alt : Alt [] [] := by
  refine ⟨_,plainRule [] (.head _) rfl rfl empty,?_⟩
  exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem snoc {xs ps ys : Source} {p : CodePoint}
    (a : Alt xs ps) (b : Term p ys) : Alt (xs ++ ys) (ps ++ [p]) := by
  obtain ⟨node,left,l⟩ := a
  obtain ⟨term,right,r⟩ := b
  rw [Alt,sequence_snoc]
  refine ⟨_,?_,l.next r env (input (xs ++ ys))⟩
  refine plainRule [.call .Alternative pass,.call .Term pass] (.tail _ (.head _)) rfl rfl ?_
  exact Builds.plus left right

theorem assemble (f : CodePoint → Source)
    (read : ∀ p, Simple p.val → Term p (f p)) (ps : Source)
    (h : ∀ p ∈ ps, Simple p.val) : Alt (ps.flatMap f) ps := by
  suffices aux : ∀ ys, Alt (ys.flatMap f) ys → Alt ((ys ++ ps).flatMap f) (ys ++ ps) from
    aux [] empty_alt
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro ys before
    have step := snoc before (read p (h p (.head _)))
    have a : Alt ((ys ++ [p]).flatMap f) (ys ++ [p]) := by simpa using step
    simpa using ih (fun q mem => h q (.tail _ mem)) (ys ++ [p]) a

theorem at_root {ps xs : Source} (a : Alt xs ps) (calm : Calm (xs.map Fin.val)) :
    ∃ d : Parse grammar .Pattern goal (input xs), ordered d ∧ Represents (root d) (sequence ps) := by
  obtain ⟨node,derives,means⟩ := a
  let disj := prod .Disjunction xs [node]
  have disjRead : Single .Disjunction pass xs [node] :=
    plainRule [.call .Alternative pass] (.head _) rfl rfl derives
  have result : Single .Pattern goal xs [disj] :=
    plainRule [.call .Disjunction pass] (.head _) rfl rfl disjRead
  obtain ⟨d,ok,tree⟩ := result (Derivation.done (ts := [])) True.intro
    (by rw [List.append_nil,AnnexAudit.Priority.spelled];exact calm)
  have head {ys} (r : Parse grammar .Pattern goal ys) : r.forest = [root r] := by
    cases r with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  rw [← List.append_nil (input xs)]
  refine ⟨d,ok,?_⟩
  have eq := List.singleton_inj.mp ((head d).symm.trans tree)
  rw [eq]
  exact (means.single .Disjunction _ _ (.inr rfl)).single .Pattern _ _ (.inl rfl)

theorem valid {xs} (d : Parse grammar .Pattern goal xs)
    (a : Represents (root d) s) : validPattern true (root d) = true := by
  have no : locatedNodes .GroupSpecifier (root d) = [] := a.free []
  have names : validGroupNames (root d) = true := by simp [validGroupNames,namedGroups,no]
  have head : ∃ children, root d = .production .Pattern xs (bindArgs grammar env goal) children := by
    cases d with
    | call _ _ _ _ next => cases next; exact ⟨_,rfl⟩
  obtain ⟨children,h⟩ := head
  have checked := a.valid (root d)
  have count := a.counted
  rw [h] at checked count names ⊢
  let node := Node.production .Pattern xs (bindArgs grammar env goal) children
  change (if decide (countLeftCapturingParensWithin node < 2^32 - 1) && validGroupNames node then
      node.fold (fun n below => validPatternNode true false node
        (countLeftCapturingParensWithin node) n && below.all id) else false) = true
  rw [count,names]
  exact checked

theorem success_alt {xs ps} (a : Alt xs ps) (calm : Calm (xs.map Fin.val)) :
    ∃ node, success true xs false false node ∧ Represents node (sequence ps) := by
  obtain ⟨d,o,h⟩ := at_root a calm
  have pass : accepted true false false false xs (root d) :=
    ⟨0,d,ordered_recursively _ o,rfl,h.counted.symm,valid d h⟩
  refine ⟨root d,⟨root d,pass,?_⟩,h⟩
  rw [h.unnamed];simp

theorem calm_plain {ps : Source} (h : ∀ p ∈ ps, Simple p.val) : Calm (ps.map Fin.val) := by
  intro n m
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
  have ok := h p mem
  simp [Simple] at ok
  simp [ok]

theorem calm_chunk {p : CodePoint} (ok : Simple p.val) : Calm ((chunk p).map Fin.val) := by
  unfold chunk
  split
  all_goals first | exact calm_plain (by simpa using ok) |
    simp only [Calm,List.map_cons,List.map_nil,List.forall_mem_cons] <;> decide

theorem calm_escaped {ps : Source} (h : ∀ p ∈ ps, Simple p.val) :
    Calm ((ps.flatMap chunk).map Fin.val) := by
  intro n mem
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp m
  exact calm_chunk (h p hp) q.val (List.mem_map_of_mem member)

theorem plain_success {ps : Source} (h : ∀ p ∈ ps, Simple p.val) :
    ∃ node, success true ps false false node ∧ Represents node (sequence ps) := by
  have built := assemble (fun p => [p]) plain ps h
  have ident (xs : Source) : xs.flatMap (fun p => [p]) = xs := by
    induction xs <;> simp_all
  rw [ident] at built
  exact success_alt built (calm_plain h)

theorem escaped_success {ps : Source} (h : ∀ p ∈ ps, Simple p.val) :
    ∃ node, success true (ps.flatMap chunk) false false node ∧ Represents node (sequence ps) :=
  success_alt (assemble chunk escaped ps h) (calm_escaped h)

end Ecma262.RegExp.Reader.Respell.AnnexMixed

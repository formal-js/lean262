module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteCount

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The right subtree and separator are reused verbatim. Both the
Pattern and its top Disjunction receive a new exact source span. -/
def branch (ts : Grammar.Stream) (e : Env) (x y : Node) : Node :=
  .production .Pattern ts e [.production .Disjunction ts e [x,.terminal (input [124]),y]]

variable {k : Context} {x x' y : Node} {e : Env} {ts us : Grammar.Stream}

/-- The replacement in the first alternative contributes no capture
and no GroupSpecifier. All names, including repeated names located in
distinct alternatives, occur in the second subtree at their old paths. -/
structure Rewrite (k : Context) (x x' : Node) : Prop where
  old : Clean k x
  new : Clean k x'
  same : ∃ s, Represents k x s ∧ Represents k x' s

def visit (nt : NT) (node : Node) (below : List (List Nat → List LocatedNode))
    (path : List Nat) : List LocatedNode :=
  (if node.symbol == some nt then [LocatedNode.mk node path] else []) ++
    below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

def locs (nt : NT) (node : Node) := node.fold (visit nt)

theorem folded (node : Node) (f : Node → List α → α) :
    node.fold f = f node (node.children.map (Node.fold f)) := Grammar.Node.fold_eq node f

theorem paths {nt : NT} {node : Node} {pre : List Nat} {loc : LocatedNode}
    (found : loc ∈ locs nt node pre) : ∃ tail, loc.path = pre ++ tail := by
  unfold locs at found
  induction node using Supplemental.childrenInduction generalizing pre with
  | step node ih =>
    rw [folded,visit,List.mem_append] at found
    rcases found with here|down
    · split at here
      · cases List.mem_singleton.mp here;exact ⟨[],(List.append_nil _).symm⟩
      contradiction
    obtain ⟨⟨f,i⟩,pos,sub⟩ := List.mem_flatMap.mp down
    rw [List.mem_zipIdx_iff_getElem?,List.getElem?_map] at pos
    obtain ⟨x,e,eq⟩ := Option.map_eq_some_iff.mp pos
    dsimp only at e eq sub
    subst f
    obtain ⟨tail,path⟩ := ih x (List.mem_of_getElem? e) sub
    exact ⟨i :: tail,by simpa using path⟩

theorem counted (h : Clean k x) :
    countLeftCapturingParensWithin (branch ts e x y) = countLeftCapturingParensWithin y := by
  change 0 + [0 + [countLeftCapturingParensWithin x,0,countLeftCapturingParensWithin y].sum].sum = _
  simp [h.counted]

theorem before (h : Clean k x) (tail : List Nat) :
    countLeftCapturingParensBefore (branch ts e x y) (0 :: 2 :: tail) =
      countLeftCapturingParensBefore y tail := by
  rw [countLeftCapturingParensBefore]
  simp only [branch,Node.children,List.getElem?_cons_zero,Option.bind_eq_bind,Option.bind_some,
    List.take_zero,List.sum_nil,List.map_nil,Nat.add_zero]
  rw [countLeftCapturingParensBefore]
  simp [Node.children,isCapturingGroup,h.counted]
  rw [show countLeftCapturingParensWithin (.terminal (input [124])) = 0 from rfl]
  cases countLeftCapturingParensBefore y tail <;> simp

theorem located (h : Clean k x) :
    locatedNodes .GroupSpecifier (branch ts e x y) = locations y [0,2] := by
  change (locations x [0,0] ++ ([] ++ (locations y [0,2] ++ []))) ++ [] = _
  simp [h.free]

theorem Rewrite.groupSpecifiers (h : Rewrite k x x') :
    locatedNodes .GroupSpecifier (branch ts e x y) =
      locatedNodes .GroupSpecifier (branch us e x' y) := (located h.old).trans (located h.new).symm

theorem Rewrite.named (h : Rewrite k x x') :
    namedGroups (branch ts e x y) = namedGroups (branch us e x' y) := by
  unfold namedGroups;rw [h.groupSpecifiers (us := us)]

theorem Rewrite.matching (h : Rewrite k x x') (name : Node) :
    groupSpecifiersThatMatch (branch ts e x y) name =
      groupSpecifiersThatMatch (branch us e x' y) name := by
  unfold groupSpecifiersThatMatch;rw [h.named (us := us)]

theorem decoded {ls : List LocatedNode} {groups : List (LocatedNode × JSString)}
    (ok : ls.mapM (fun v => do pure (v,← capturingGroupName v.node)) = some groups)
    (g : LocatedNode × JSString) (m : g ∈ groups) : g.1 ∈ ls := by
  induction ls generalizing groups with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,⟨_,_,rfl⟩,_,next,rfl⟩ := ok
    rcases List.mem_cons.mp m with rfl|mem
    · exact .head _
    exact .tail _ (ih next mem)

theorem suffix {groups : List (LocatedNode × JSString)}
    (h : Clean k x) (ok : namedGroups (branch ts e x y) = some groups)
    (g : LocatedNode × JSString) (m : g ∈ groups) : ∃ tail, g.1.path = 0 :: 2 :: tail := by
  have mem := decoded ok g m
  rw [located h] at mem
  exact paths (nt := .GroupSpecifier) (node := y) (pre := [0,2]) mem

theorem map_eq {α β : Type} {f g : α → Option β} {xs : List α}
    (agree : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,agree x (.head _),ih (fun y m => agree y (.tail _ m))]

theorem Rewrite.names (h : Rewrite k x x') :
    captureNames (branch ts e x y) = captureNames (branch us e x' y) := by
  unfold captureNames
  rw [← h.named (ts := ts)]
  cases eq : namedGroups (branch ts e x y) with
  | none => rfl
  | some gs =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    apply map_eq
    intro pair m
    obtain ⟨tail,path⟩ := suffix h.old eq pair m
    rw [path,before h.old,before h.new]

theorem Rewrite.indices (h : Rewrite k x x') (name : Node) :
    namedIndices (branch ts e x y) name = namedIndices (branch us e x' y) name := by
  unfold namedIndices groupSpecifiersThatMatch
  rw [← h.named (ts := ts)]
  cases eq : namedGroups (branch ts e x y) with
  | none => cases capturingGroupName name <;> rfl
  | some gs =>
    cases capturingGroupName name with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      apply map_eq
      intro loc m
      obtain ⟨⟨node,n⟩,mem,found⟩ := List.mem_filterMap.mp m
      dsimp only at found
      split at found
      · cases found
        obtain ⟨tail,path⟩ := suffix h.old eq _ mem
        dsimp only at path
        rw [path,before h.old,before h.new]
      contradiction



private def separates (u v : List Nat) (split : LocatedNode) :=
  let left := split.path ++ [0]
  let right := split.path ++ [2]
  split.node.children.length == 3 &&
    ((left.isPrefixOf u && right.isPrefixOf v) || (left.isPrefixOf v && right.isPrefixOf u))

/-- Occurrences in either left branch cannot separate two groups in
the right branch. The outermost bar cannot separate those groups either. -/
private theorem only_right (u v : List Nat) :
    mightBothParticipate (branch ts e x y) (0 :: 2 :: u) (0 :: 2 :: v) =
      !((locs .Disjunction y [0,2]).any (separates (0 :: 2 :: u) (0 :: 2 :: v))) := by
  let test := separates (0 :: 2 :: u) (0 :: 2 :: v)
  let root := LocatedNode.mk (.production .Disjunction ts e [x,.terminal (input [124]),y]) [0]
  have l : (locs .Disjunction x [0,0]).any test = false := by
    apply List.any_eq_false.mpr
    intro p m
    obtain ⟨tail,eq⟩ := paths m
    change ¬ separates _ _ p = true
    rw [separates,eq]
    simp [List.isPrefixOf]
  have top : test root = false := rfl
  change (!((([root] ++ (locs .Disjunction x [0,0] ++ ([] ++
    (locs .Disjunction y [0,2] ++ [])))) ++ []).any test)) = _
  simp only [List.any_append,List.any_cons,l,top,List.any_nil,Bool.false_or,Bool.or_false]
  rfl

theorem all_eq {α : Type} {f g : α → Bool} {xs : List α}
    (agree : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,List.all_cons,agree x (.head _),ih (fun y m => agree y (.tail _ m))]

theorem Rewrite.validGroups (h : Rewrite k x x') :
    validGroupNames (branch ts e x y) = validGroupNames (branch us e x' y) := by
  unfold validGroupNames
  rw [← h.named (ts := ts)]
  cases eq : namedGroups (branch ts e x y) with
  | none => rfl
  | some gs =>
    simp only [Id.run,pure]
    apply all_eq
    intro a ma
    apply all_eq
    intro b mb
    obtain ⟨i,ai⟩ := suffix h.old eq a ma
    obtain ⟨j,bj⟩ := suffix h.old eq b mb
    rw [ai,bj,only_right,only_right]

end Ecma262.RegExp.Reader.UnicodeRewrite

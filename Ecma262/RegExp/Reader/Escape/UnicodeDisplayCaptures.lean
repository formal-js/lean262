module

public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.RegExp.Reader.Escape.Ready

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar PatternGrammar Respell
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def collect (nt : NT) (node : Node) (below : List (List Nat → List LocatedNode))
    (path : List Nat) : List LocatedNode :=
  (if node.symbol == some nt then [LocatedNode.mk node path] else []) ++
    below.zipIdx.flatMap fun (child,i) => child (path ++ [i])

/-- Every path emitted by the occurrence traversal is in the domain
of CountLeftCapturingParensBefore. The proof keeps the prefix already
consumed by the fold separate from the residual indexing path. -/
private theorem index {nt : NT} {node : Node} {loc : LocatedNode} {pre : List Nat}
    (found : loc ∈ node.fold (collect nt) pre) :
    ∃ tail n, loc.path = pre ++ tail ∧ countLeftCapturingParensBefore node tail = some n := by
  induction node using Supplemental.childrenInduction generalizing pre with
  | step node ih =>
    rw [Ecma262.Grammar.Node.fold_eq,collect,List.mem_append] at found
    rcases found with here|down
    · split at here
      · cases List.mem_singleton.mp here
        exact ⟨[],0,(List.append_nil _).symm,rfl⟩
      contradiction
    obtain ⟨⟨f,i⟩,pos,sub⟩ := List.mem_flatMap.mp down
    rw [List.mem_zipIdx_iff_getElem?,List.getElem?_map] at pos
    obtain ⟨x,e,eq⟩ := Option.map_eq_some_iff.mp pos
    dsimp only at e eq sub
    subst f
    obtain ⟨tail,n,path,number⟩ := ih x (List.mem_of_getElem? e) sub
    refine ⟨i :: tail,(isCapturingGroup node).toNat +
      ((node.children.take i).map countLeftCapturingParensWithin).sum + n,by simpa using path,?_⟩
    rw [countLeftCapturingParensBefore,e]
    simp only [Option.bind_eq_bind,Option.bind_some,number,Option.pure_def]

theorem numbered {nt : NT} {node : Node} {loc : LocatedNode} (found : loc ∈ locatedNodes nt node) :
    ∃ n, countLeftCapturingParensBefore node loc.path = some n := by
  obtain ⟨tail,n,eq,ok⟩ := index (nt := nt) (node := node) (pre := []) found
  rw [eq]
  exact ⟨n,ok⟩

private theorem numbered_all {node : Node} {locs : List LocatedNode} {named : List (LocatedNode × JSString)}
    (all : ∀ l ∈ locs, ∃ n, countLeftCapturingParensBefore node l.path = some n)
    (decode : locs.mapM (fun loc => do pure (loc,← capturingGroupName loc.node)) = some named) :
    ∃ names, named.mapM (fun (loc,name) => do pure (← countLeftCapturingParensBefore node loc.path,name)) =
      some names := by
  induction locs generalizing named with
  | nil =>
    cases decode
    exact ⟨[],rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at decode
    obtain ⟨_,⟨s,_,rfl⟩,_,next,rfl⟩ := decode
    obtain ⟨n,count⟩ := all x (.head _)
    obtain ⟨names,named⟩ := ih (fun l m => all l (.tail _ m)) next
    exact ⟨(n,s) :: names,by rw [List.mapM_cons,named];simp only [count,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some]⟩

theorem pattern_names {node : Node} {annex : Bool} (valid : validPattern annex node = true) :
    ∃ names, captureNames node = some names := by
  have groups : validGroupNames node = true := by
    unfold validPattern at valid
    split at valid
    · dsimp only at valid
      split at valid
      · rename_i test
        exact (Bool.and_eq_true_iff.mp test).2
      contradiction
    contradiction
  unfold validGroupNames at groups
  cases e : namedGroups node with
  | none => rw [e] at groups;contradiction
  | some xs =>
    rw [captureNames,e]
    exact numbered_all (fun _ found => numbered found) e

theorem parse_valid {a u v : Bool} {src : Source} {tree : Node}
    (ok : success a src u v tree) : validPattern a tree = true := by
  unfold success at ok
  split at ok
  · contradiction
  split at ok
  · rename_i test
    cases (Bool.and_eq_true_iff.mp test).1
    obtain ⟨first,initial,final⟩ := ok
    split at final
    · obtain ⟨_,_,_,_,_,valid⟩ := final
      exact valid
    · cases final
      obtain ⟨_,_,_,_,_,valid⟩ := initial
      exact valid
  · obtain ⟨_,_,_,_,_,valid⟩ := ok
    exact valid

/-- The name component of Ready follows from ParsePattern, in both
passes of the Annex B BMP grammar as well as in the main grammar. -/
theorem initialized {slots : Slots} (flags : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (compiled : ∃ fn, compile slots.pattern slots.annexB slots.record = some fn) :
    Ready slots := ⟨flags,parsed,compiled,pattern_names (parse_valid parsed)⟩

end Ecma262.RegExp.Reader.UnicodeDisplay

module

public import Ecma262.Runtime.RegExpParticipation.Shape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

inductive Route : Node → List Nat → Node → Prop
  | here {node : Node} : Route node [] node
  | via {node x y : Node} {i : Nat} {path : List Nat} (idx : node.children[i]? = some x)
      (next : Route x path y) : Route node (i::path) y

private def visit (nt : NT) (node : Node) (below : List (List Nat → List LocatedNode))
    (p : List Nat) : List LocatedNode :=
  (if node.symbol == some nt then [⟨node,p⟩] else []) ++
    below.zipIdx.flatMap fun (child,i) => child (p ++ [i])

private def listing (nt : NT) (node : Node) := node.fold (visit nt)
variable {nt : NT}

private theorem visit_iff (loc : LocatedNode) (nt : NT) (node : Node) (p : List Nat) :
    loc ∈ listing nt node p ↔
      (node.symbol = some nt ∧ loc = ⟨node,p⟩) ∨
      ∃ i child, node.children[i]? = some child ∧ loc ∈ listing nt child (p ++ [i]) := by
  unfold listing
  rw [fold_eq,visit,List.mem_append]
  apply or_congr
  · split <;> simp_all
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨fn,i⟩,idx,member⟩
      rw [List.mem_zipIdx_iff_getElem?,List.getElem?_map] at idx
      obtain ⟨x,e,eq⟩ := Option.map_eq_some_iff.mp idx
      dsimp only at e eq
      subst fn
      exact ⟨i,x,e,member⟩
    · rintro ⟨i,x,e,member⟩
      exact ⟨⟨listing nt x,i⟩,List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_map,e];rfl),member⟩

theorem Route.listed (route : Route node p x) (tag : x.symbol = some nt) :
    (⟨x,p⟩ : LocatedNode) ∈ locatedNodes nt node := by
  suffices ∀ q, (⟨x,q++p⟩ : LocatedNode) ∈ listing nt node q from this []
  induction route with
  | here => intro q;exact (visit_iff ..).mpr (.inl ⟨tag,by simp⟩)
  | @via node child x i p idx _ ih =>
    intro q
    exact (visit_iff ..).mpr (.inr ⟨i,child,idx,by simpa using ih tag (q++[i])⟩)

private theorem route_of_list {loc : LocatedNode} (found : loc ∈ listing nt node p) :
    ∃ suffix, loc.path = p ++ suffix ∧ Route node suffix loc.node ∧ loc.node.symbol = some nt := by
  induction node using Supplemental.childrenInduction generalizing p with
  | step node ih =>
    rcases (visit_iff ..).mp found with ⟨tag,rfl⟩ | ⟨i,x,idx,next⟩
    · exact ⟨[],by simp,.here,tag⟩
    · obtain ⟨tail,eq,route,tag⟩ := ih x (List.mem_of_getElem? idx) next
      exact ⟨i::tail,by simpa using eq,.via idx route,tag⟩

theorem listed_route {loc : LocatedNode} (found : loc ∈ locatedNodes nt node) :
    Route node loc.path loc.node ∧ loc.node.symbol = some nt := by
  obtain ⟨q,e,route,tag⟩ := route_of_list (nt := nt) (node := node) (p := []) found
  rw [e];exact ⟨route,tag⟩

/-- A capture identified by its 0-based register and the exact path of
its GroupSpecifier, not by equality of the subtrees or source text. -/
inductive Site : Node → Nat → Nat → JSString → List Nat → Prop
  | here {node x : Node} {name : JSString} {b : Nat}
      (mark : isCapturingGroup node = true) (idx : node.children[1]? = some x)
      (spec : x.symbol = some .GroupSpecifier) (decoded : capturingGroupName x = some name) :
      Site node b b name [1]
  | via {node x : Node} {k b i : Nat} {name : JSString} {p : List Nat}
      (idx : node.children[k]? = some x)
      (site : Site x (start node b k) i name p) : Site node b i name (k::p)

theorem Site.inside (site : Site node b i name p) : Inside node b i := by
  induction site with
  | @here node x name b mark _ _ _ =>
    have pos : 0 < count node := by rw [count_eq];simp [marked,mark];omega
    exact ⟨Nat.le_refl _,by omega⟩
  | via idx _ ih => exact ih.up idx

theorem Site.identified (site : Site node b i name p) :
    ∃ x, Route node p x ∧ x.symbol = some .GroupSpecifier ∧ capturingGroupName x = some name := by
  induction site with
  | here _ idx tag decoded => exact ⟨_,.via idx .here,tag,decoded⟩
  | via idx _ ih =>
    obtain ⟨_,route,tag,decoded⟩ := ih
    exact ⟨_,.via idx route,tag,decoded⟩

theorem Site.unique (site : Site node b i name p) (other : Site node b j name p) : i = j := by
  induction site generalizing j with
  | here =>
    cases other with
    | here => rfl
    | via _ nested => cases nested
  | via idx sub ih =>
    cases other with
    | here => cases sub
    | via loc nested =>
      cases loc.symm.trans idx
      exact ih nested

theorem Site.down (site : Site node b i name (k::p)) (idx : node.children[k]? = some x)
    (more : p ≠ []) : Site x (start node b k) i name p := by
  cases site with
  | here => contradiction
  | via loc nested => cases loc.symm.trans idx;exact nested

theorem separated (route : Route node path tree) (tag : tree.symbol = some .Disjunction)
    (size : tree.children.length = 3)
    (a : Site node b i name (path ++ 0::p)) (z : Site node b j name (path ++ 2::q)) :
    Apart node b i j := by
  induction route generalizing b with
  | here =>
    cases a with
    | via l u =>
      cases z with
      | via r v => exact .fork tag size l r u.inside v.inside
  | @via node x y k path idx next ih =>
    exact .child idx (ih tag size (a.down idx (by simp)) (z.down idx (by simp)))

end Ecma262.Runtime.RegExpParticipation

module

public import Ecma262.Runtime.RegExpParticipation.Paths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

variable {ls : List (LocatedNode × JSString)} {loc : LocatedNode}

private theorem decoded {xs : List LocatedNode}
    (ok : xs.mapM (fun t => do pure (t,← capturingGroupName t.node)) = some ls) (here : loc ∈ xs) :
    ∃ a, capturingGroupName loc.node = some a ∧ (loc,a) ∈ ls := by
  induction xs generalizing ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,⟨a,found,rfl⟩,_,next,rfl⟩ := ok
    rcases List.mem_cons.mp here with rfl|member
    · exact ⟨_,found,.head _⟩
    · obtain ⟨b,e,idx⟩ := ih next member
      exact ⟨_,e,.tail _ idx⟩

def Named (node : Node) := ∀ {p x}, Route node p x → x.symbol = some .GroupSpecifier →
  ∃ a, capturingGroupName x = some a

theorem Named.down (all : Named node) (idx : node.children[k]? = some x) : Named x :=
  fun route tag => all (.via idx route) tag

theorem valid_named (valid : validGroupNames node = true) : Named node := by
  intro p x route tag
  unfold validGroupNames at valid
  cases e : namedGroups node with
  | none => rw [e] at valid;contradiction
  | some groups =>
    obtain ⟨a,b,_⟩ := decoded e (route.listed tag)
    exact ⟨a,b⟩

theorem valid_groups (valid : validPattern annex node = true) : validGroupNames node = true := by
  unfold validPattern at valid
  split at valid
  · dsimp only at valid
    split at valid
    · rename_i test
      exact (Bool.and_eq_true _ _ |>.mp test).2
    · contradiction
  · contradiction

private theorem Site.member (site : Site node b i name p) (ok : namedGroups node = some ls) :
    ∃ x, (LocatedNode.mk x p,name) ∈ ls := by
  obtain ⟨x,route,tag,eq⟩ := site.identified
  obtain ⟨a,e,mem⟩ := decoded ok (route.listed tag)
  cases e.symm.trans eq
  exact ⟨x,mem⟩

private theorem opposite (a : Site node 0 i name p) (z : Site node 0 j name q)
    (member : loc ∈ locatedNodes .Disjunction node) (size : loc.node.children.length = 3)
    (l : (loc.path ++ [0]) <+: p) (r : (loc.path ++ [2]) <+: q) :
    Apart node 0 i j := by
  obtain ⟨tail,e⟩ := l
  obtain ⟨last,d⟩ := r
  obtain ⟨route,tag⟩ := listed_route member
  subst p q
  exact separated (p := tail) (q := last) route tag size (by simpa using a) (by simpa using z)

/-- Distinct occurrences with equal decoded names have to lie on
opposite sides of a real grammar disjunction. -/
theorem distinct (valid : validGroupNames node = true)
    (a : Site node 0 i name p) (z : Site node 0 j name q) (ne : i ≠ j) :
    Apart node 0 i j ∨ Apart node 0 j i := by
  have diff : p ≠ q := by rintro rfl;exact ne (a.unique z)
  unfold validGroupNames at valid
  cases e : namedGroups node with
  | none => rw [e] at valid;contradiction
  | some groups =>
    rw [e] at valid
    obtain ⟨x,first⟩ := a.member e
    obtain ⟨y,second⟩ := z.member e
    simp only [Id.run,pure,List.all_eq_true] at valid
    have split := valid _ first _ second
    simp only [diff,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,mightBothParticipate,Bool.not_not,
      List.any_eq_true,Bool.and_eq_true] at split
    simp at split
    obtain ⟨loc,member,size,both⟩ := split
    rcases both with ⟨l,r⟩|⟨l,r⟩
    · exact .inl (opposite a z member size l r)
    · exact .inr (opposite z a member size l r)

end Ecma262.Runtime.RegExpParticipation

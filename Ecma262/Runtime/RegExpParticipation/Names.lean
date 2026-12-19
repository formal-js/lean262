module

public import Ecma262.Runtime.RegExpParticipation.Separation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

open RegExpResults (resultCaptureNames)
open RegExpResultsAudit (Name names_size)

def Names (node : Node) (ns : List Name) :=
  ∀ {i name}, ns[i]? = some (some name) → ∀ b, ∃ p, Site node b (b+i) name p

private theorem forest {xs : List Node}
    (desc : ∀ x ∈ xs, ∃ ns, resultCaptureNames x = some ns ∧ Names x ns) :
    ∃ ys, (xs.map resultCaptureNames).mapM id = some ys ∧
      ∀ i name, ys.flatten[i]? = some (some name) → ∀ b,
        ∃ k child path, xs[k]? = some child ∧ Site child (b + before xs k) (b+i) name path := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨here,nested⟩ := List.forall_mem_cons.mp desc
    obtain ⟨ns,eq,groups⟩ := here
    obtain ⟨ys,other,children⟩ := ih nested
    refine ⟨ns :: ys,by simp [List.mapM_cons,eq,other],?_⟩
    intro i name idx b
    rw [List.flatten_cons] at idx
    by_cases first : i < ns.length
    · rw [List.getElem?_append_left first] at idx
      obtain ⟨p,site⟩ := groups idx b
      exact ⟨0,a,p,rfl,site⟩
    · have le := Nat.le_of_not_gt first
      rw [List.getElem?_append_right le] at idx
      obtain ⟨k,c,p,found,site⟩ := children _ _ idx (b+ns.length)
      refine ⟨k+1,c,p,found,?_⟩
      rw [show before (a::xs) (k+1) = ns.length + before xs k by simp [before,names_size a eq,count],
        ← Nat.add_assoc]
      rw [show b+ns.length+(i-ns.length) = b+i by omega] at site
      exact site

private theorem under {ns : List Name} (marked : isCapturingGroup node = true)
    (tail : ∀ i name, ns[i]? = some (some name) → ∀ b,
      ∃ k child path, node.children[k]? = some child ∧
        Site child (b + before node.children k) (b+i) name path)
    (label : Name) (ok : ∀ name, label = some name → ∀ b, Site node b b name [1]) :
    Names node (label::ns) := by
  intro i name seen b
  cases i with
  | zero => exact ⟨[1],ok name (Option.some.inj seen) b⟩
  | succ i =>
    obtain ⟨k,x,p,idx,site⟩ := tail i name seen (b+1)
    rw [show b+1+i = b+(i+1) by omega] at site
    exact ⟨_,.via idx (by simpa only [start,RegExpParticipation.marked,marked,Bool.toNat_true] using site)⟩

/-- Every decoded name is recovered from the actual occurrence of the
corresponding GroupSpecifier using register offsets in preorder. -/
theorem decode (all : Named node) : ∃ ns, resultCaptureNames node = some ns ∧ Names node ns := by
  induction node using Supplemental.childrenInduction with
  | step node ih =>
    obtain ⟨ys,collected,nested⟩ := forest (xs := node.children) (fun x mem => by
      obtain ⟨k,idx⟩ := List.getElem?_of_mem mem
      exact ih x mem (Named.down all idx))
    unfold resultCaptureNames
    rw [fold_eq]
    unfold resultCaptureNames at collected
    rw [collected]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases tag : isCapturingGroup node with
    | false =>
      refine ⟨ys.flatten,rfl,?_⟩
      intro i name seen b
      obtain ⟨k,x,p,idx,site⟩ := nested i name seen b
      exact ⟨_,.via idx (by simpa only [start,marked,tag,Bool.toNat_false,Nat.add_zero] using site)⟩
    | true =>
      simp only [↓reduceIte]
      split
      · rename_i a ts env cs y z eq
        let spec := Node.production .GroupSpecifier ts env cs
        have idx : node.children[1]? = some spec := by rw [eq];rfl
        obtain ⟨name,found⟩ := all (.via idx .here) rfl
        refine ⟨some name :: ys.flatten,?_,under tag nested _ ?_⟩
        · simp only [← show spec = Node.production .GroupSpecifier ts env cs from rfl,found,
            Option.bind_some]; rfl
        · rintro _ eq b
          cases eq
          exact .here tag idx rfl found
      · exact ⟨none::ys.flatten,rfl,under tag nested _ (by intros;contradiction)⟩

theorem Route.contains (route : Route node p x) (yes : x.contains .GroupName = true) :
    node.contains .GroupName = true := by
  induction route with
  | here => exact yes
  | via idx _ ih =>
    unfold Node.contains
    rw [fold_eq]
    exact (Bool.or_eq_true _ _).mpr (.inr (List.any_eq_true.mpr
      ⟨_,List.mem_map_of_mem (List.mem_of_getElem? idx),ih yes⟩))

theorem Route.shape (route : Route node p x) (shaped : Shaped node) : Shaped x := by
  induction route with
  | here => exact shaped
  | via idx _ ih => exact ih (shaped.descend idx)

theorem Names.named {ns : List Name} (all : Names node ns) (shape : Shaped node)
    (has : some name ∈ ns) : node.contains .GroupName = true := by
  obtain ⟨i,found⟩ := List.getElem?_of_mem has
  obtain ⟨_,site⟩ := all found 0
  obtain ⟨x,route,tag,_⟩ := site.identified
  exact route.contains ((route.shape shape).named tag)

end Ecma262.Runtime.RegExpParticipation

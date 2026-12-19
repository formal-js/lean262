module

public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Traversal
open Supplemental

private def visit (check : Bool → Node → ModuleResult Unit)
    (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer node
  check strict node
  for (child, walk) in node.children.zip below do
    walk (strict || StrictMode.childStrict pending node child)
      (if strict then false else StrictMode.pendingArrow node child)

/-- Lift a pointwise check through the exact strictness traversal, including
its pending-mode flag. The pointwise hypothesis works in either mode. -/
theorem walk {P : Node → Prop} {n : Node} (h : P n)
    (child : ∀ {x}, P x → ∀ y ∈ x.children, P y) (check : Bool → Node → ModuleResult Unit)
    (ok : ∀ node, P node → ∀ strict, check strict node = .ok ()) (outer : Bool) :
    forEachWithMode outer n check = .ok () := by
  suffices go : ∀ a b, n.fold (visit check) a b = .ok () from go outer false
  induction n using childrenInduction with
  | step n below =>
    have ih := fun x mem => below x mem (child h x mem)
    intro a b
    have many (xs : List Node)
        (steps : ∀ x ∈ xs, ∀ u v, x.fold (visit check) u v = .ok ()) :
        (do
          for (child, run) in xs.zip (xs.map (Node.fold (visit check))) do
            let strict := StrictMode.mode a n
            run (strict || StrictMode.childStrict b n child)
              (if strict then false else StrictMode.pendingArrow n child) : ModuleResult Unit) =
          .ok () := by
      induction xs with
      | nil => rfl
      | cons x xs tail =>
        simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,steps x (.head _)]
        exact tail (fun m mem => steps m (.tail _ mem))
    have shape : n.fold (visit check) = visit check n (n.children.map (Node.fold (visit check))) := by
      cases n <;> simp only [Node.fold,Node.children,fold_children,List.map_nil]
    rw [shape]
    unfold visit
    simp only [ok n h]
    exact many _ ih

end Ecma262.Grammar.Traversal

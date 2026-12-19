module

public import Ecma262.Runtime.ClassAudit.Build
public import Ecma262.Runtime.ClassAudit.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar ScriptSyntax ClassDefinition
open LoopAudit (compile pieces slot)

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat}
    {tail : Bool} {nt : NT} {ps : List Piece} {node : Node} {p : Piece}
    {ts : Stream} {params : List Argument}

/-- Only the list-bearing class children contribute to the current
class. In particular no class nested in a heritage or method leaks in. -/
def project : Piece → List Node
  | .classTail _ es | .elements es => es.map IR.ClassElement.node
  | _ => []

inductive Origins : List Node → List Piece → Prop
  | nil : Origins [] []
  | cons (head : classElements n = project part) (tail : Origins ns rest) : Origins (n :: ns) (part :: rest)

theorem Origins.flatten {ns : List Node} (ok : Origins ns ps) :
    ns.flatMap classElements = ps.flatMap project := by
  induction ok with
  | nil => rfl
  | cons h _ ih => simp only [List.flatMap_cons,h,ih]

def nested : List NT := [.ClassDeclaration,.ClassExpression,.ClassTail,.ClassBody,.ClassElementList]

private theorem folds (step : Node → List (List Node) → List Node) (ns : List Node) :
    Node.foldChildren step ns = ns.map (Node.fold step) := by
  induction ns with
  | nil => rw [Node.foldChildren,List.map_nil]
  | cons x xs ih => rw [Node.foldChildren,List.map_cons,ih]

theorem nested_source (kind : nt ∈ nested) (d : Parse source nt params ts)
    (origins : Origins (root d).children ps) :
    classElements (root d) = ps.flatMap project := by
  rw [← origins.flatten]
  cases d with
  | call _ _ sub _ more =>
    cases more
    change classElements (.production nt _ _ sub.forest) = sub.forest.flatMap classElements
    unfold classElements
    rw [Node.fold,folds]
    simp only [nested,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem preserve (kind : nt ∈ [.ClassTail,.ClassBody,.ClassElementList])
    (d : Parse source nt params ts) (origins : Origins (root d).children ps)
    (ok : Build r cfg (root d) path nt ps p) :
    classElements (root d) = project p := by
  rw [nested_source (by simp only [List.mem_cons,List.not_mem_nil,or_false] at kind; simp [nested,kind]) d origins]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl <;> cases ok <;> simp [project]

theorem preserve_element (d : Parse source .ClassElement params ts)
    (ok : Build r cfg (root d) path .ClassElement ps p) :
    classElements (root d) = project p := by
  have single : classElements (root d) = [root d] := by
    cases d with
    | call _ _ sub _ more =>
      cases more
      change classElements (.production .ClassElement _ _ sub.forest) = _
      unfold classElements
      rw [Node.fold]
      rfl
  rw [single]
  cases ok <;> rfl

structure Corresponds (tree : ClassSyntax) (node : Node) : Prop where
  source : tree.source = sourceText node.span
  elements : tree.elements.map ClassElementSyntax.node = classElements node
  constructor : (constructor tree).map ClassElementSyntax.node = constructorMethod node
  others : (nonConstructors tree).map ClassElementSyntax.node = nonConstructorElements node

theorem corresponds {n : Option JSString} {h : Option IR.Exp} {es : List IR.ClassElement}
    (src : classElements node = (kw :: bindingPiece n ++ [Piece.classTail h es]).flatMap project) :
    Corresponds (syntaxTree r cfg node h es) node := by
  have same : (syntaxTree r cfg node h es).elements.map ClassElementSyntax.node = classElements node := by
    rw [src]
    cases n <;> simp [syntaxTree,bindingPiece,project,kw,List.map_map,Function.comp_def]
  exact ⟨rfl,same,constructor_agrees _ _ same,nonConstructors_agree _ _ same⟩



private theorem elements_eq (n : Node) :
    classElements n =
    match n.symbol with
    | some .ClassDeclaration | some .ClassExpression | some .ClassTail
    | some .ClassBody | some .ClassElementList => n.children.flatMap classElements
    | some .ClassElement => [n]
    | _ => [] := by
  cases n <;> simp only [classElements,Node.fold,folds,Node.children] <;> rfl

theorem element_symbol (n : Node) : ∀ item ∈ classElements n, item.symbol = some .ClassElement := by
  induction n using Node.rec (motive_2 := fun xs =>
    ∀ x ∈ xs, ∀ item ∈ classElements x, item.symbol = some .ClassElement) with
  | terminal => intro _ mem; simp [elements_eq, Node.symbol] at mem
  | nil _ h => cases h
  | cons x xs ih rest y h z proof =>
    rcases List.mem_cons.mp h with rfl|mem
    · exact ih _ proof
    · exact rest _ mem _ proof
  | token _ _ _ ih | production _ _ _ _ ih =>
    intro item mem
    rw [elements_eq] at mem
    split at mem
    all_goals first
      | exact False.elim (List.not_mem_nil mem)
      | obtain rfl := List.mem_singleton.mp mem
        assumption
      | obtain ⟨child,member,found⟩ := List.mem_flatMap.mp mem
        exact ih _ member _ found

theorem descriptions_match {es : List ClassElementSyntax} (body : Node)
    (shape : body.symbol = some .ClassBody)
    (source : es.map ClassElementSyntax.node = classElements body) :
    Private.descriptions es = privateBoundIdentifiers body := by
  have single (e : ClassElementSyntax) (member : e ∈ es) :
      e.node.symbol = some .ClassElement :=
    element_symbol body _ (by rw [← source]; exact List.mem_map_of_mem member)
  rw [privateBoundIdentifiers,shape,← source,Private.descriptions]
  clear source
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := single e (by simp)
    have tail := ih (fun _ m => single _ (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,tail,List.map_cons,List.filterMap_cons]
    simp only [privateBoundIdentifiers,head,List.filterMap_cons,List.filterMap_nil]
    split <;> rfl

end Ecma262.Runtime.ClassAudit

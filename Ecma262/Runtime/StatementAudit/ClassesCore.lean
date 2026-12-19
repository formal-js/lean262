module

public import Ecma262.Runtime.StatementAudit.Classes
public import Ecma262.Runtime.ExpressionCoverage.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax SourceCode StrictMode
open ExpressionCoverage (Context Input Valid Within core core_typed valid_script)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {r : Realm} {opts : Options} {src : Source} {n x y z root : Node}
    {s : Site} {nt k : NT} {ts : Stream} {ρ : Env} {xs : List Node}
    {start path : List Nat} {ctx : Context}

def emptyElement (x : Node) := match x.children with
  | [.terminal _] => true
  | _ => false

/-- Inspect this class's own element list. The separate expression test
handles everything occurring in the heritage, including nested classes.
The grammar proves the singleton word production is exactly a semicolon. -/
def simpleTree (x : Node) := (classElements x).all emptyElement

theorem Route.within (p : Route root start x path) : Within root x := by
  induction p with
  | self => exact .self _
  | child _ _ idx ih => exact (ih.child (List.mem_of_getElem? idx)).position

theorem Route.valid (p : Route root start x path)
    (good : Valid (ExpressionCoverage.Classes.strict ctx) root) :
    Valid (ExpressionCoverage.Classes.strict ctx) x := by
  induction p with
  | self => exact good
  | child _ _ idx ih => exact ih.child (List.mem_of_getElem? idx) (fun _ => rfl)

theorem declaration_strict (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration) :
    Valid (ExpressionCoverage.Classes.strict (ExpressionCoverage.script r opts n)) s.tree := by
  have valid := valid_script ok req.occurrence req.inheritance
  refine ⟨valid.complete,?_⟩
  intro rest node b hit query
  apply valid.every rest node b hit
  obtain ⟨_,_,_,shape⟩ := req.production
  rw [shape] at query ⊢
  cases rest <;> simp only [atPath,mode,Node.symbol,beq_self_eq_true,Bool.or_true] at query ⊢ <;>
    exact query

private theorem no_elements_in_heritage (called : Called (base r) (.production .ClassHeritage ts ρ xs))
    (m : x ∈ xs) : classElements x = [] := by
  cases heritage called with | word next =>
  cases next with | call _ finish =>
  cases finish
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> rfl

/-- No ClassElement can cross the heritage boundary. A route is allowed
to descend into the LeftHandSideExpression for translation, but this
child cannot contribute an element to the enclosing class. -/
theorem Route.projects (p : Route root start x path) (origin : Origin (base r) root)
    (member : z ∈ classElements x) : z ∈ classElements root := by
  induction p with
  | self => exact member
  | @child _ k u σ ys pos child above kind idx ih =>
    have m := List.mem_of_getElem? idx
    apply ih
    by_cases here : k = .ClassHeritage
    · subst k
      rw [no_elements_in_heritage (above.called origin rfl) m] at member
      contradiction
    have flat : classElements (.production k u σ ys) = ys.flatMap classElements := by
      unfold classElements
      rw [Node.fold,Supplemental.fold_children,List.flatMap_def]
      simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | rfl
    rw [flat]
    exact List.mem_flatMap.mpr ⟨_,m,member⟩

theorem Route.empty (route : Route s.tree s.path x path)
    (req : Request r n y s .ClassDeclaration) (test : simpleTree s.tree = true)
    (tag : x.symbol = some .ClassElement) : emptyElement x = true := by
  apply List.all_eq_true.mp test
  apply route.projects req.original
  cases x with
  | terminal => contradiction
  | token | production => cases tag; exact .head _

theorem empty_members (empty : emptyElement x = true) : Members r opts n x path := by
  intro i z slot k _ tag
  unfold emptyElement at empty
  split at empty
  · rename_i shape
    rw [shape] at slot
    have mem := List.mem_singleton.mp (List.mem_of_getElem? slot)
    cases mem
    contradiction
  · contradiction

theorem Route.heritage (route : Route s.tree s.path x path)
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration) (clean : core s.tree = true)
    (tag : x.symbol = some .ClassHeritage) : Demand r opts n x path := by
  cases x with
  | terminal => contradiction
  | token => exact False.elim (route.not_token req rfl)
  | production k ts ρ xs =>
    cases tag
    have gen := route.called req.original rfl
    have valid := route.valid (declaration_strict ok req)
    cases Classes.heritage gen with | word next =>
    cases next with | call lhs finish =>
    cases finish
    intro expr slot _
    cases slot
    have sub : Input (ExpressionCoverage.Classes.strict (ExpressionCoverage.script r opts n))
        .LeftHandSideExpression _ :=
      ⟨ExpressionCoverage.Classes.retained lhs,valid.child (.tail _ (.head _)) (fun _ => rfl)⟩
    have loc := (route.within.child (.tail _ (.head _))).position
    exact (core_typed clean loc (by decide) (by decide) sub).expression (1::path) false

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (clean : core s.tree = true) (test : simpleTree s.tree = true) :
    Ready r opts n y s k := by
  subst k
  apply ready_of_children req rfl
  intro x path route
  split
  · rename_i tag
    exact empty_members (route.empty req test tag)
  · rename_i tag
    exact route.heritage ok req clean tag
  · exact True.intro

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (clean : core s.tree = true) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_core ok req kind clean test)

end Ecma262.Runtime.StatementAudit.Classes

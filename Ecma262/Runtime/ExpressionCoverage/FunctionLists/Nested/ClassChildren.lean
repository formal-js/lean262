module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.ClassBlock

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open ExpressionCoverage.Classes (strict)
open StatementAudit.Classes (Route levels)

theorem route {start : List Nat} (p : Route root start x path) (h : walk root = true) : walk x = true := by
  induction p with
  | self => exact h
  | child _ wrappers index ih =>
    have safe : ∀ k ∈ NT.ClassDeclaration :: levels, k ≠ .StatementListItem := by decide
    exact sub ih (safe _ wrappers) (List.mem_of_getElem? index)

theorem ancestor (h : walk root = true) (top : root.symbol = some .ClassDeclaration)
    (direct : ExpressionCoverage.Classes.Direct root x) :
    walk x = true := by
  obtain ⟨t,mem,_,_,path⟩ := direct
  exact route path ((peel h (by rw [top]; decide)).2 _ mem)

theorem classChildren (tag : root.symbol = some .ClassDeclaration) (h : walk root = true)
    (site : Site (strict ctx) root) (s : Directive.Supply (strict ctx) root)
    (ready : Supplied (strict ctx) accepts root) :
    ExpressionCoverage.Classes.Children ctx root where
  heritage _ _ _ _ z _ pos input := (s.smaller z pos).typed (by decide) (by decide) input
  member e _ element direct z mem pos k kind input path := by
    have seen := (peel (ancestor h tag direct) (by rw [element]; decide)).2 _ mem
    have args := supply_down s pos.position
    have part := site.down pos.position
    have list : Supplied (strict ctx) accepts z :=
      fun y p => ready y (pos.position.trans p)
    have fields := (ExpressionCoverage.Classes.Fields.ready s.smaller).below pos.position
    simp only [ExpressionCoverage.Classes.memberKinds,StatementAudit.Classes.elementKinds,
      List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl
    · exact ExpressionCoverage.Classes.Methods.member input fields (classMethod part args input seen list) path
    · exact ExpressionCoverage.Classes.Fields.member input fields path
    · exact classBlock part args input seen list path

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested

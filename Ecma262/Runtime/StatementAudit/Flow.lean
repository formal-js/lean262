module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Control
public import Ecma262.Runtime.StatementAudit.DirectTest
public import Ecma262.Runtime.StatementAudit.Core

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Flow
open Grammar ScriptSyntax SourceCode
open ExpressionCoverage (Within script valid_script)
open ExpressionCoverage.FunctionLists.Nested (rootScript special walk inBlock Induction item supply_down)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {src : Source}
  {ts us : Stream} {ρ σ : Env} {xs : List Node} {pos path : List Nat} {test : NT → Node → Bool}

def ordinary : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] =>
      ExpressionCoverage.FunctionLists.Nested.control stmt
  | _ => false

def statement (x : Node) : Bool :=
  ordinary x || (special x && x.children.all walk)

def direct (test : NT → Node → Bool) : Node → Bool := Node.fold fun node below =>
  if node.symbol == some .StatementListItem then inspect test node || statement node
  else below.all id

theorem child (yes : direct test (.production k ts ρ xs) = true) (other : k ≠ .StatementListItem)
    (mem : x ∈ xs) : direct test x = true := by
  unfold direct at yes
  rw [Node.fold,Supplemental.fold_children] at yes
  change (if (some k == some NT.StatementListItem) then inspect test _ || statement _
    else (xs.map (direct test)).all id) = true at yes
  rw [ite_eq_right (fun h => other (Option.some.inj (beq_iff_eq.mp h)))] at yes
  exact List.all_eq_true.mp yes _ (List.mem_map_of_mem mem)

theorem member (d : Direct x path y pos) (pass : direct test x = true) : direct test y = true := by
  induction d with
  | first => exact child pass (by decide) (.head _)
  | prior _ ih => exact ih (child pass (by decide) (.head _))
  | last => exact child pass (by decide) (.tail _ (.head _))

theorem cases_at (req : Request r n y s k) (pass : direct test n = true) :
    test k s.tree = true ∨ statement y = true := by
  obtain ⟨_,_,_,_,_,_,rfl,d,f⟩ := req.direct
  have hit := member d (child (child pass (by decide) (.head _)) (by decide) (.head _))
  obtain ⟨_,_,_,rfl⟩ := f.production
  unfold direct at hit
  rw [Node.fold] at hit
  change (inspect test _ || statement _) = true at hit
  exact (Bool.or_eq_true_iff.mp hit).imp_left fun h => f.inspect_item h req.tag

theorem local_at (ok : Accepted .script (sourceFeatures r opts) src n)
    (expr : ExpressionCoverage.Script.covers n = true) (req : Request r n y s k)
    (pass : statement y = true) : Local r opts (config r (base r) n) y s := by
  obtain ⟨a,b,α,β,x,pos,eq,d,f⟩ := req.direct
  have start : Inherit n [0,0] x := by
    rw [eq]
    have first : Inherit (tree a b α β x) [] (tree a b α β x) := by intro outer rest; rfl
    exact (first.child (i := 0) (by decide) rfl).child (by decide) rfl
  have loc := d.found (n := n) (by rw [eq]; rfl)
  have v := valid_script ok loc (d.inherit_mode start)
  rcases Bool.or_eq_true_iff.mp pass with pass|added
  case inr =>
    have here : Within n y := ⟨_,loc⟩
    have supply := ExpressionCoverage.Script.directive_supply ok expr n (.self _)
    obtain ⟨yes,below⟩ := Bool.and_eq_true_iff.mp added
    have ih : Induction y := fun _ _ _ supply source valid test => item supply source valid test
    obtain ⟨p,h,no⟩ := (inBlock (supply_down supply here) ((rootScript ok).down here) v yes below ih).2 pos false
    exact ⟨p,by rw [← f.compile_eq];exact h.run,h.top,h.brk rfl,h.cont rfl,no⟩
  unfold ordinary at pass
  split at pass
  · have here := ((show Within n _ from ⟨_,loc⟩).child (.head _)).position
    have supply := ExpressionCoverage.Script.directive_supply ok expr n (.self _)
    obtain ⟨p,run,h⟩ := ExpressionCoverage.FunctionLists.Nested.branch supply (rootScript ok) here
      (ExpressionCoverage.FunctionLists.Jumps.child_valid v (by decide) (.head _)) pass (0::pos) false
    refine ⟨p,?_,?_,(h.clear rfl).1,(h.clear rfl).2,h.noResource⟩
    · rw [← f.compile_eq]
      exact ExpressionCoverage.FunctionBody.pass .item run
    · obtain ⟨ds,eq,names⟩ := h.source
      refine ⟨_,eq,?_,?_⟩
      · simp [lexical,h.lex]; rfl
      · simp only [variables,List.flatMap_cons,List.flatMap_nil,List.append_nil]; exact names
  · contradiction

end Ecma262.Runtime.StatementAudit.Flow

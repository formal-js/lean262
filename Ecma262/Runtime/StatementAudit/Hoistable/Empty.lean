module

public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode ParameterAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node}
    {nt : NT} {f : Frame} {d : Form} {path : List Nat} {s : Site}

private theorem absent (no : x.contains nt = false) :
    x.symbol ≠ some nt ∧ ∀ child ∈ x.children, child.contains nt = false := by
  have eq : x.contains nt = (x.symbol == some nt || x.children.any (Node.contains nt)) := by
    cases x <;> simp [Node.contains,Node.fold,Node.children,Supplemental.fold_children]
  simpa [eq,List.any_eq_false] using no

theorem tree_operands (a : x.contains .Initializer = false) (b : x.contains .BindingPattern = false) :
    operands r opts cfg path x := by
  induction x using Supplemental.childrenInduction generalizing path with
  | step x ih =>
    have ⟨a,sa⟩ := absent a
    have ⟨b,sb⟩ := absent b
    have all (i : Nat) : allAt path i (x.children.map fun child => fun p => operands r opts cfg p child) := by
      generalize eq : x.children = nodes at ih sa sb ⊢
      clear eq a b
      induction nodes generalizing i with
      | nil => trivial
      | cons y ys tail =>
        exact ⟨ih _ (.head _) (sa _ (.head _)) (sb _ (.head _)),
          tail _ (fun _ m => ih _ (.tail _ m)) (fun _ m => sa _ (.tail _ m)) (fun _ m => sb _ (.tail _ m))⟩
    have z := all 0
    unfold operands at z ⊢
    cases x <;> rw [Node.fold]
    · trivial
    · rw [Supplemental.fold_children];exact z
    · rw [Supplemental.fold_children]
      split <;> first | trivial | exact z | (rename_i eq; cases eq; contradiction)

/-- Empty code with an arbitrary list of identifier parameters, including
a trailing comma or an identifier rest parameter. -/
def Plain (x : Node) : Prop :=
  ∃ d : Form, x = d.node ∧ d.parameters.contains .BindingPattern = false ∧
    d.parameters.contains .Initializer = false ∧
    ∃ ts ρ, d.code.children = [.production .FunctionStatementList ts ρ []]

private theorem same_parts {d e : Form} (eq : d.node = e.node) :
    d.parameters = e.parameters ∧ d.code.children = e.code.children := by
  have flags : d.async = e.async ∧ d.generator = e.generator := by
    have tags : d.kind = e.kind := (Node.production.inj eq).1
    unfold Form.kind goal at tags
    cases da : d.async <;> cases dg : d.generator <;>
      cases ea : e.async <;> cases eg : e.generator <;>
      rw [da,dg,ea,eg] at tags <;> first | contradiction | exact ⟨rfl,rfl⟩
  have args : d.args = e.args := (Node.production.inj eq).2.2.2
  unfold Form.args Form.body Form.bodyFrame at args
  rw [flags.1,flags.2] at args
  cases ea : e.async <;> cases eg : e.generator
  all_goals
    simp only [ea,eg,ite_true,Bool.false_eq_true,ite_false,Bool.true_or,Bool.false_or,
      List.nil_append,List.cons_append,List.cons.injEq,ParameterAudit.Frame.node,
      Form.block,Node.production.injEq] at args
    exact ⟨by simp_all only [Form.parameters,Frame.node,Node.production.injEq],by simp_all only⟩

theorem plain_operands (plain : Plain x) : OperandChildren r opts n path x := by
  obtain ⟨d,rfl,none,no,empty⟩ := plain
  intro e eq _ _ _
  obtain ⟨ps,code⟩ := same_parts eq
  rw [ps] at none no
  rw [code] at empty
  exact ⟨tree_operands no none,empty_body empty⟩

theorem local_plain (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (m : k ∈ kinds) (plain : Plain s.tree) :
    Local r opts (config r (base r) n) y s :=
  local_of_operands ok req m (fun _ _ => plain_operands plain)

end Ecma262.Runtime.StatementAudit.Hoistable

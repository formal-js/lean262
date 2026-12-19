module

public import Ecma262.Runtime.AssignmentAudit.Refinement
public import Ecma262.Runtime.AssignmentAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar Grammar.ASI ScriptSyntax LogicalAudit ReferenceRecords
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {r : Realm} {opts : Options} {cfg c : Config} {path : List Nat} {tail : Bool}
    {lhs op rhs a b : Node} {kind : Op} {ts : Stream} {ρ : Env} {x y : Syntax.Expr}

theorem corresponds (form : Form lhs op rhs kind) (direct : Direct lhs kind)
    (left : compile r opts lhs (0::path) cfg false = .ok (.expr x))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y))
    (valid : kind.allowed (target r opts cfg lhs) = true)
    (ok : kind.allowed x.target = true) :
    CompilesTo r opts cfg path tail (tree ts ρ lhs op rhs) (fun δ => kind.effects δ r x y) := by
  refine ⟨valueExpr (kind.code x y),?_,rfl,rfl,by cases kind <;> rfl,?_⟩
  · rw [compiled form direct left right,valid,ok]
    rfl
  · intro δ h final out
    change run δ ((valueExpr (kind.code x y)).eval r) h final out ↔ _
    rw [Op.eval_code,value_result,program]

def destructure (δ : Dispatch) (r : Realm) (p : IR.Pattern) (y : Syntax.Expr) :
    Effect Value :=
  followed (evaluateValue δ r (y.eval r)) fun v =>
    followed (run δ (p.denote r v none)) fun _ => success v

theorem pattern_corresponds {token : Stream} {p : IR.Pattern}
    (sym : lhs.symbol = some .AssignmentPattern)
    (word : spelling token = [61])
    (left : compile r opts lhs (0::path) cfg false = .ok (.pattern (.assignment p)))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    CompilesTo r opts cfg path tail (tree ts ρ lhs (.terminal token) rhs)
      (fun δ => destructure δ r p y) := by
  refine ⟨{code := .destructure p y.code},?_,rfl,rfl,rfl,?_⟩
  · apply DestructuringAudit.assignment_bridge
    · have terminal : (Node.terminal token).fold (compileNode r opts) (1::path) cfg false =
          .ok (.word [61]) := Operator.compile_word (kind := .plain) (.plain word)
      unfold compile at left right
      simp only [DestructuringAudit.children,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
        List.mapM_cons,List.mapM_nil,Nat.reduceAdd,no_tail,Bool.and_false,Bool.false_and,left,terminal,right]
      rfl
    · simp [validExpressionNode,ExpressionErrors.validAssignment,sym,Supplemental.terminal,
        show (Node.terminal token).symbol = none by rfl,Node.text,Node.span,word]
  · intro δ h final out
    change run δ (Destructuring.assignmentEvaluation r ⟨fun v => p.denote r v none⟩ (y.eval r))
      h final out ↔ _
    rw [DestructuringAudit.assignment_expression]
    rcases out with err|(_|_) <;>
      simp [asOperand,destructure,followed_error,followed_ok,success]

/-- Recursive compilation of the restored children is the only compiler
input here. The direct and pattern branches have distinct child types.
The former checks the syntax-directed target before the child results,
then also checks the target metadata of the translated reference. -/
def Meaning (kind : Op) (span : Stream) (ρ : Env) (lhs op rhs : Node) : Prop :=
  let parent := tree span ρ lhs op rhs
  (Form lhs op rhs kind ∧ Direct lhs kind ∧
    ∀ (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool),
      (kind.allowed (target r opts cfg lhs) = false →
        compile r opts parent path cfg tail = .error .syntaxError) ∧
      ∀ (x y : Syntax.Expr),
        compile r opts lhs (0::path) cfg false = .ok (.expr x) →
        compile r opts rhs (2::path) cfg false = .ok (.expr y) →
        if kind.allowed (target r opts cfg lhs) && kind.allowed x.target then
          CompilesTo r opts cfg path tail parent (fun δ => kind.effects δ r x y)
        else compile r opts parent path cfg tail = .error .syntaxError) ∨
  (kind = .plain ∧ lhs.symbol = some .AssignmentPattern ∧
    ∃ token, op = .terminal token ∧ spelling token = [61] ∧
    ∀ (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
        (p : IR.Pattern) (y : Syntax.Expr),
      compile r opts lhs (0::path) cfg false = .ok (.pattern (.assignment p)) →
      compile r opts rhs (2::path) cfg false = .ok (.expr y) →
      CompilesTo r opts cfg path tail parent (fun δ => destructure δ r p y))

theorem Form.meaning (form : Form lhs op rhs kind)
    (ready : fullyRefined (tree ts ρ lhs op rhs) = true) :
    Meaning kind ts ρ lhs op rhs := by
  have direct := form.direct ready
  refine .inl ⟨form,direct,?_⟩
  intro r opts cfg path tail
  refine ⟨invalid form direct,?_⟩
  intro x y left right
  split
  · rename_i both
    obtain ⟨static,ok⟩ := Bool.and_eq_true_iff.mp both
    exact corresponds form direct left right static ok
  · rename_i bad
    rw [compiled form direct left right,ite_eq_right bad]

theorem restored_meaning (form : Form lhs op rhs kind)
    (change : Replacement c ρ lhs op rhs kind a b) (mask : List Bool) :
    Meaning kind (written mask ts) ρ (restoreSpans mask a) (restoreSpans (middleMask mask a) op)
      (restoreSpans (rightMask mask a op) b) := by
  have ready := (form.refined_iff (ts := ts)).mpr ⟨a,b,rfl,change⟩
  have complete := (fullyRefined_restore mask _).trans ready.complete
  rw [restore_tree] at complete
  cases change with
  | direct l r ordinary =>
    have current : Form a op b kind :=
      ⟨l.refines.symbol.symm.trans form.left,form.middle,r.refines.symbol.symm.trans form.right⟩
    exact (current.restored mask).meaning complete
  | pattern plain literal parsed l r =>
    subst kind
    obtain ⟨left,middle,right⟩ := form
    cases middle with
    | plain word =>
      have sym := (DestructuringAudit.refined_assignment (ts := ts) left literal word right
        parsed l r).2
      have restored := (restored_symbol mask _).trans sym
      exact .inr ⟨rfl,restored,_,rfl,word,
        fun _ _ _ _ _ _ _ => pattern_corresponds restored word⟩

/-- From an actual store production, for every complete choice of
supplemental parses and ASI mask. The effect statement quantifies over
the dispatch, both heaps, and all normal and abrupt outcomes. -/
theorem store_derivation (member : rule ∈ stores)
    (d : Derivation c (productions c) ρ rule.rhs (ts ++ rest) rest)
    (step : FullyRefines c (.production .AssignmentExpression ts ρ d.forest) out)
    (mask : List Bool) :
    ∃ lhs op rhs kind a b,
      d.forest = [lhs,op,rhs] ∧ Form lhs op rhs kind ∧
      out = tree ts ρ a op b ∧ Replacement c ρ lhs op rhs kind a b ∧
      let x := restoreSpans mask a
      let tok := restoreSpans (middleMask mask a) op
      let y := restoreSpans (rightMask mask a op) b
      restoreSpans mask out = tree (written mask ts) ρ x tok y ∧
      Meaning kind (written mask ts) ρ x tok y := by
  obtain ⟨lhs,op,rhs,kind,eq,form⟩ := extract member d
  rw [eq] at step
  obtain ⟨a,b,rfl,change⟩ := form.refined step
  exact ⟨_,_,_,_,_,_,eq,form,rfl,change,rfl,restored_meaning form change mask⟩

end Ecma262.Runtime.AssignmentAudit

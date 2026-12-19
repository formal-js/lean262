module

public import Ecma262.Grammar.ASI

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

/-- Give a semicolon weight two and any other token weight one. This
lets a single lower-bound check distinguish the one-token EmptyStatement
from an expression missing its semicolon. -/
private def weight (word : List Nat) : Nat := if word = [59] then 2 else 1

private def measure (ts : Stream) := (ts.map fun t => weight (t.text.map Fin.val)).sum

private theorem add (xs ys : Stream) : measure (xs ++ ys) = measure xs + measure ys := by
  simp [measure]

private def heavy : List NT :=
  [.ScriptBody,.StatementList,.StatementListItem,.Statement,.Declaration,
   .BlockStatement,.Block,.VariableStatement,.EmptyStatement,.ExpressionStatement,
   .IfStatement,.BreakableStatement,.ContinueStatement,.BreakStatement,.ReturnStatement,
   .WithStatement,.LabelledStatement,.ThrowStatement,.TryStatement,.DebuggerStatement,
   .IterationStatement,.SwitchStatement,.DoWhileStatement,.WhileStatement,.ForStatement,
   .ForInOfStatement,.HoistableDeclaration,.ClassDeclaration,.LexicalDeclaration,.FunctionDeclaration,
   .GeneratorDeclaration,.AsyncFunctionDeclaration,.AsyncGeneratorDeclaration,.UsingDeclaration,.AwaitUsingDeclaration,
   .ClassTail,.LabelledItem]

private def minimum (n : NT) : Nat := if heavy.contains n then 2 else 0

private def cost : Atom → Nat
  | .call n _ => minimum n
  | .word word => weight word
  | _ => 0

private def total (body : List Atom) := (body.map cost).sum

private theorem cons : total (a::tail) = cost a + total tail := by simp [total]

private theorem lower (mem : r ∈ productions c n) : minimum n ≤ total r.rhs := by
  unfold minimum
  split
  · rename_i h
    have ok : heavy.all (fun j => (productions c j).all (fun a => decide (2 ≤ total a.rhs))) := by
      rcases c with ⟨_|_,_,_|_,_,_,_⟩ <;> rfl
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp ok _ (List.contains_iff_mem.mp h)) _ mem)
  · exact Nat.zero_le _

private theorem bound (d : Derivation c (productions c) env body ts rest) :
    total body + measure rest ≤ measure ts := by
  induction d with
  | done => simp [total]
  | chars _ _ ih =>
    simp only [cons,cost,add]
    omega
  | word h _ ih =>
    rw [cons,←h]
    simp only [measure,List.map_cons,List.sum_cons,cost] at ih ⊢
    omega
  | char _ _ ih | token _ _ _ ih =>
    simp only [cons,cost]
    simp only [measure,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | skip _ ih | noLT _ _ ih | look _ _ ih => simpa [cons,cost] using ih
  | take _ ih => simp only [cons,cost]; rw [cons] at ih; omega
  | call mem _ _ _ _ ih more =>
    have := lower mem
    simp only [cons,cost,add]
    rw [add] at ih
    omega

/-- In any configuration, the only possible one-token Script is an
explicit semicolon. In particular an isolated regexp needs EOF ASI. -/
theorem incomplete (notSemi : t.text.map Fin.val ≠ [59]) :
    ¬Nonempty (Parse c .Script args [t]) := by
  rintro ⟨p⟩
  generalize eq : [t] = ts at p
  cases p with
  | call mem _ sub _ tail =>
    cases tail
    simp only [List.append_nil] at eq sub
    subst_vars
    change _ ∈ rulesScript at mem
    obtain rfl := List.mem_singleton.mp mem
    cases sub with
    | skip next => cases next
    | take next =>
      have bad := bound next
      have m : measure [t] = 1 := by
        change weight (t.text.map Fin.val) + 0 = 1
        unfold weight
        rw [ite_eq_right notSemi]
      rw [m] at bad
      exact (by decide : ¬2+0 ≤ 1) bad

end Ecma262.Grammar.Chart.SingleExpression

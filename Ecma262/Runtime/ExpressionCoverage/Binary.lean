module

public import Ecma262.Runtime.ExpressionCoverage.Binary.Assembly

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Binary
open Grammar ScriptSyntax LoopAudit StatementAudit
open StatementAudit.Bindings (Retained Row)
open SyntaxCoverage (binaryLevels dispatch)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {ctx : Context} {k : NT} {x : Node}

private theorem word_piece (u : Grammar.Stream) :
    PieceAt ctx k xs path tail 1 (.terminal u) (.word (spelling u)) := rfl

/-- All precedence levels from exponentiation through comma, including
the private-name form of 'in' and the auxiliary coalescing head. -/
theorem output (p : Input ctx k x) (m : k ∈ binaryLevels) (children : Ready ctx x) :
    Output ctx k x := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨atoms,check,row⟩ := grammar p m
  intro path tail
  have get {j : NT} {x : Node} := operand (j := j) (x := x) (path := path) (tail := tail) p.valid m children
  unfold rowOK at check
  split at check
  · simp at check
    cases row with
    | call sub last =>
      cases last
      obtain ⟨_,code,info⟩ := get 0 rfl check.1.1 sub
      exact one_case m check.2 code (info check.1.2)
  · simp at check
    cases row with
    | call l second =>
      cases second with
      | word word third =>
        cases third with
        | call r last =>
          cases last
          obtain ⟨_,a,_⟩ := get 0 rfl check.1.1 l
          obtain ⟨_,b,_⟩ := get 2 rfl check.1.2 r
          exact infix_case m (by rw [word]; exact check.2) a (word_piece _) b
  · simp at check
    obtain ⟨⟨lkind,rkind⟩,rfl⟩ := check
    cases row with
    | call l second =>
      cases second with
      | call op third =>
        cases third with
        | call r last =>
          cases last
          obtain ⟨_,a,_⟩ := get 0 rfl lkind l
          obtain ⟨_,b,_⟩ := get 2 rfl rkind r
          obtain ⟨_,known,op⟩ := mult_piece (k := k) (xs := _) (path := path) (tail := tail) op
          exact infix_case m known a op b
  · simp at check
    obtain ⟨⟨rfl,rfl⟩,rkind⟩ := check
    cases row with
    | token second =>
      cases second with
      | word w third =>
        cases third with
        | call r last =>
          cases last
          obtain ⟨right,b,_⟩ := get 2 rfl rkind r
          have valid := valid_child p.valid m (.head _)
          obtain ⟨name,a⟩ := private_piece (k := k) (xs := _) (path := path) (tail := tail) valid
          obtain ⟨eval,eq⟩ := private_result (ctx := ctx) (tail := tail) (b := right) m name
          rw [←w] at eq
          exact ⟨_,(compile_expr m (three m a (word_piece _) b) .privateName).trans eq,
            fun _ => plain (composite m (.inl rfl)) eval⟩
  · simp at check
    obtain ⟨⟨⟨⟨test,yes⟩,no⟩,rfl⟩,rfl⟩ := check
    cases row with
    | call d t1 =>
      cases t1 with
      | word q t2 =>
        cases t2 with
        | call l t3 =>
          cases t3 with
          | word colon t4 =>
            cases t4 with
            | call r last =>
              cases last
              obtain ⟨cond,a,_⟩ := get 0 rfl test d
              obtain ⟨y,b,_⟩ := get 2 rfl yes l
              obtain ⟨z,c,_⟩ := get 4 rfl no r
              obtain ⟨eval,eq⟩ := conditional_result (ctx := ctx) (tail := tail)
                (a := cond) (b := y) (d := z) m
              rw [←q,←colon] at eq
              exact ⟨_,(compile_expr m (five m a b c) .five).trans eq,
                fun _ => plain (composite m (.inr ⟨_,_,rfl⟩)) eval⟩
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.Binary

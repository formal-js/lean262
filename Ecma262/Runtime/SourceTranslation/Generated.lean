module

public import Ecma262.Runtime.SourceTranslation.Operators
public import Ecma262.Runtime.SyntaxCoverage

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The operator spelling and operand positions at every production
from exponentiation through conditional and comma expressions. -/
inductive Layout : NT → List Atom → Prop where
  | chain (tag : nt ∈ layers) (a : x ≠ .MultiplicativeOperator) :
      Layout nt [.call x args]
  | binary (word : (nt,w) ∈ infixWords) (a : x ≠ .MultiplicativeOperator)
      (b : y ≠ .MultiplicativeOperator) :
      Layout nt [.call x args,.word w,.call y params]
  | multiply : Layout .MultiplicativeExpression
      [.call .MultiplicativeExpression args,.call .MultiplicativeOperator [],
       .call .ExponentiationExpression params]
  | conditional : Layout .ConditionalExpression
      [.call .ShortCircuitExpression args,.word [63],.call .AssignmentExpression yes,
       .word [58],.call .AssignmentExpression no]
  | privateIn : Layout .RelationalExpression
      [.token .PrivateIdentifier [],.word [105,110],.call .ShiftExpression args]

theorem layouts (c : Config) :
    ∀ nt ∈ SyntaxCoverage.binaryLevels, ∀ rule ∈ productions c nt, Layout nt rule.rhs := by
  repeat' first
    | exact Layout.chain (by decide) (by decide)
    | exact Layout.binary (by decide) (by decide) (by decide)
    | exact Layout.multiply
    | exact Layout.conditional
    | exact Layout.privateIn
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | exact fun _ h => nomatch h

/-- The only non-expression operand in this family is a separately
derived MultiplicativeOperator. Its spelling is recovered from the rule. -/
def Operands (children : List Node) : Prop :=
  ∀ x ∈ children, x.symbol ≠ none → x.symbol ≠ some .MultiplicativeOperator → Expression x

private theorem factor_word (rule : r ∈ productions c .MultiplicativeOperator)
    (d : Derivation c (productions c) ρ r.rhs ts rest) :
    ∃ w, d.forest = [.terminal w] ∧ spelling w ∈ factors := by
  change r ∈ rulesMultiplicativeOperator at rule
  simp only [rulesMultiplicativeOperator,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl | rfl | rfl
  all_goals
    cases d with
    | word eq tail =>
      cases tail
      refine ⟨_,rfl,?_⟩
      simp [spelling,eq,factors]

theorem Layout.build (layout : Layout nt atoms)
    (d : Derivation c (productions c) ρ atoms ts rest)
    (inputs : Operands d.forest) :
    Expression (.production nt span env d.forest) := by
  cases layout with
  | chain tag n =>
    cases d with
    | call _ _ _ _ tail =>
      cases tail
      exact .chain tag (inputs _ (.head _) (by simp [Node.symbol]) (by simpa [Node.symbol] using n))
  | binary op a b =>
    cases d with
    | call _ _ _ _ rest =>
      cases rest with
      | word eq tail =>
        cases tail with
        | call _ _ _ _ done =>
          cases done
          exact .binary (by simpa [spelling,eq] using op)
            (inputs _ (.head _) (by simp [Node.symbol]) (by simpa [Node.symbol] using a))
            (inputs _ (.tail _ (.tail _ (.head _))) (by simp [Node.symbol])
              (by simpa [Node.symbol] using b))
  | multiply =>
    cases d with
    | call _ _ _ _ rest =>
      cases rest with
      | call rule _ sub _ tail =>
        cases tail with
        | call _ _ _ _ done =>
          cases done
          obtain ⟨w,single,op⟩ := factor_word rule sub
          simp only [Derivation.forest,single] at inputs ⊢
          exact .factor op (inputs _ (.head _) (by simp [Node.symbol]) (by simp [Node.symbol]))
            (inputs _ (.tail _ (.tail _ (.head _))) (by simp [Node.symbol]) (by simp [Node.symbol]))
  | conditional =>
    cases d with
    | call _ _ _ _ rest =>
      cases rest with
      | word question rest =>
        cases rest with
        | call _ _ _ _ rest =>
          cases rest with
          | word colon rest =>
            cases rest with
            | call _ _ _ _ done =>
              cases done
              exact .conditional (by simp [spelling,question]) (by simp [spelling,colon])
                (inputs _ (.head _) (by simp [Node.symbol]) (by simp [Node.symbol]))
                (inputs _ (.tail _ (.tail _ (.head _))) (by simp [Node.symbol]) (by simp [Node.symbol]))
                (inputs _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp [Node.symbol]) (by simp [Node.symbol]))
  | privateIn =>
    cases d with
    | token sub _ =>
      have impossible := inputs _ (.head _) (by simp [Node.symbol]) (by simp [Node.symbol])
      cases impossible

/-- No operator alternatives have to be supplied by the caller.
A single actual grammar invocation and membership of its operands
suffice, including under arbitrary Yield, Await and In settings. -/
theorem generated (parsed : Parse c nt args tokens) (level : nt ∈ SyntaxCoverage.binaryLevels)
    (inputs : Operands (root parsed).children) : Expression (root parsed) := by
  cases parsed with
  | call rule _ sub _ done =>
    cases done
    exact (layouts c nt level _ rule).build sub inputs

end Ecma262.Runtime.SourceTranslation

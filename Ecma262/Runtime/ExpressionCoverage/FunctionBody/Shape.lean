module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Assemble

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {k : NT} {x : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- The test reads the statement spine only. A returned expression may
contain any further syntax, including nested function definitions. -/
def tiny : Node → Bool
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _ []] => true
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _
      [.production .StatementList _ _ [.production .StatementListItem _ _
      [.production .Statement _ _ [.production .ReturnStatement _ _ args]]]]] =>
    match args with
    | [.terminal _,.terminal _]
    | [.terminal _,.production .Expression ..,.terminal _] => true
    | _ => false
  | _ => false

/-- A list of direct statements may itself contain nested definitions
in expression positions. The initial directive prologue is tested on
the entire body before compiling operands in the enclosing mode. -/
def straight : Node → Bool
  | b@(.production .FunctionBody _ _ [.production .FunctionStatementList _ _ [x]]) =>
      Series.items x && !hasUseStrictDirective b
  | _ => false

def ordinary (x : Node) := tiny x || straight x

def simple : Node → Bool
  | .production .GeneratorBody _ _ [code]
  | .production .AsyncFunctionBody _ _ [code]
  | .production .AsyncGeneratorBody _ _ [code] => ordinary code
  | x => ordinary x

inductive Shape : Node → Prop where
  | empty (t u : Header) : Shape (t.node .FunctionBody [u.node .FunctionStatementList []])
  | bare (d : Spine) : Shape d.bare
  | value (d : Spine) (ts : Grammar.Stream) (ρ : Env) (xs : List Node) :
      Shape (d.value (.production .Expression ts ρ xs))

  | series {ts us : Grammar.Stream} {ρ σ : Env} {x : Node}
      (test : Series.items x = true) (off : hasUseStrictDirective (Series.body ts ρ us σ x) = false) :
      Shape (Series.body ts ρ us σ x)

theorem ordinary_iff : ordinary x = true ↔ Shape x := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    case inr =>
      unfold straight at h
      split at h <;> try contradiction
      exact .series (Bool.and_eq_true_iff.mp h).1 (by simpa only [Series.body,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp h).2)
    unfold tiny at h
    split at h
    · exact .empty ⟨_,_⟩ ⟨_,_⟩
    · split at h
      · exact .bare ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_,_⟩
      · exact .value ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_,_⟩ _ _ _
      · contradiction
    · contradiction
  · intro h
    cases h <;> try rfl
    rename_i test off
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨test,by simpa only [Series.body,Bool.not_eq_true'] using off⟩))

theorem simple_wrapped (m : k ∈ wrappers) (test : simple (.production k ts ρ xs) = true) :
    ∃ us σ ys, xs = [.production .FunctionBody us σ ys] ∧
      Shape (.production .FunctionBody us σ ys) := by
  have one : ∃ y, xs = [y] ∧ ordinary y = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> rcases xs with _|⟨x,_|⟨z,zs⟩⟩ <;>
      first | contradiction | exact ⟨_,rfl,test⟩
  obtain ⟨y,rfl,h⟩ := one
  have shape := ordinary_iff.mp h
  have prod : ∃ t e cs, y = Node.production .FunctionBody t e cs := by
    cases shape <;> exact ⟨_,_,_,rfl⟩
  obtain ⟨_,_,_,rfl⟩ := prod
  exact ⟨_,_,_,rfl,shape⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionBody

module

public import Ecma262.Runtime.LoopAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open Grammar
open LoopAudit (Slot slot)

def throwSlots : List Slot :=
  [.word [116,104,114,111,119],.call .Expression,.word [59]]

def catchSlots (parameter : Bool) : List Slot :=
  if parameter then
    [.word [99,97,116,99,104],.word [40],.call .CatchParameter,.word [41],.call .Block]
  else [.word [99,97,116,99,104],.call .Block]

def finallySlots : List Slot :=
  [.word [102,105,110,97,108,108,121],.call .Block]

inductive Form where
  | caught
  | cleanup
  | both

def Form.slots : Form → List Slot
  | .caught => [.word [116,114,121],.call .Block,.call .Catch]
  | .cleanup => [.word [116,114,121],.call .Block,.call .Finally]
  | .both => [.word [116,114,121],.call .Block,.call .Catch,.call .Finally]

variable {source : Config} {args : List Argument} {ts : Stream}

set_option maxRecDepth 8192

/-- The restriction on line terminators applies to the stream after
the keyword. It is a side condition, never an extra compiler child. -/
theorem throw_shape (d : Parse source .ThrowStatement args ts) :
    sameLine ts.tail ∧ (root d).children.map slot = throwSlots := by
  cases d with
  | call rule _ sub _ rest =>
    cases rest
    change _ ∈ rulesThrowStatement at rule
    simp only [rulesThrowStatement,List.mem_singleton] at rule
    cases rule
    change sameLine _ ∧ sub.forest.map slot = throwSlots
    generalize _ ++ [] = stream at *
    cases sub with
    | word kw next =>
      cases next with
      | noLT line expression =>
        cases expression with
        | call _ _ _ _ term =>
          cases term with
          | word semi done =>
            cases done
            exact ⟨line,by simp [Derivation.forest,slot,spelling,kw,semi,throwSlots]⟩

theorem try_shape (d : Parse source .TryStatement args ts) :
    ∃ form : Form, (root d).children.map slot = form.slots := by
  cases d with
  | call rule _ sub _ rest =>
    cases rest
    change ∃ form : Form, sub.forest.map slot = form.slots
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesTryStatement at rule
    simp only [rulesTryStatement,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl|rfl
    all_goals
      cases sub; rename_i kw block
      cases block; rename_i next
      cases next; rename_i last
    · cases last
      exact ⟨.caught,by simp [Form.slots,Derivation.forest,slot,spelling,kw]⟩
    · cases last
      exact ⟨.cleanup,by simp [Form.slots,Derivation.forest,slot,spelling,kw]⟩
    · cases last; rename_i finish; cases finish
      exact ⟨.both,by simp [Form.slots,Derivation.forest,slot,spelling,kw]⟩

theorem catch_shape (d : Parse source .Catch args ts) :
    ∃ hasParameter, (root d).children.map slot = catchSlots hasParameter := by
  cases d with
  | call rule _ sub _ rest =>
    cases rest
    change ∃ flag, sub.forest.map slot = catchSlots flag
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesCatch at rule
    simp only [rulesCatch,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    all_goals cases sub; rename_i kw next
    · cases next; rename_i lp param
      cases param; rename_i close
      cases close with
      | word rp block =>
        cases block; rename_i done; cases done
        exact ⟨true,by simp [catchSlots,Derivation.forest,slot,spelling,kw,lp,rp]⟩
    · cases next; rename_i done; cases done
      exact ⟨false,by simp [catchSlots,Derivation.forest,slot,spelling,kw]⟩

theorem finally_shape (d : Parse source .Finally args ts) :
    (root d).children.map slot = finallySlots := by
  cases d with
  | call rule _ sub _ rest =>
    cases rest
    change sub.forest.map slot = finallySlots
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesFinally at rule
    simp only [rulesFinally,List.mem_singleton] at rule
    cases rule
    cases sub; rename_i kw block
    cases block; rename_i done; cases done
    simp [finallySlots,Derivation.forest,slot,spelling,kw]

theorem parameter_shape (d : Parse source .CatchParameter args ts) :
    (root d).children.map slot = [.call .BindingIdentifier] ∨
    (root d).children.map slot = [.call .BindingPattern] := by
  cases d with
  | call rule _ sub _ rest =>
    cases rest
    change sub.forest.map slot = [.call .BindingIdentifier] ∨
      sub.forest.map slot = [.call .BindingPattern]
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesCatchParameter at rule
    simp only [rulesCatchParameter,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    all_goals cases sub; rename_i done; cases done
    · exact .inl rfl
    · exact .inr rfl

end Ecma262.Runtime.TryAudit

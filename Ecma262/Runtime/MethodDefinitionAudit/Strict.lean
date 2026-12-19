module

public import Ecma262.Runtime.MethodDefinitionAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def Kind.path (k : Kind) (i : Nat) : List Nat := if k.nested then [0,i] else [i]
def Kind.keyIndex : Kind → Nat
  | .ordinary => 0
  | .asyncGenerator => 2
  | _ => 1
def Kind.paramsIndex : Kind → Nat
  | .ordinary => 2
  | .asyncGenerator => 4
  | _ => 3
def Kind.codeIndex : Kind → Nat
  | .ordinary | .getter => 5
  | .asyncGenerator => 7
  | _ => 6

variable {k : Kind} {node core : Node} {p : Parts}

theorem Definition.key_mode (d : Definition k node core p) (inherited : Bool) :
    StrictMode.atPath inherited node (k.path k.keyIndex) = some inherited := by
  cases d <;> rename_i nesting shape <;> cases shape <;>
    first | contradiction | cases inherited <;> rfl

/-- The false branches correspond to trailing punctuation, pending
arrow-head strictness, and the two class-entry tests. -/
private theorem mode (flag : Bool) :
    some ((((flag || false) || false) || false) || false) = some flag := by simp

theorem Definition.code_mode (d : Definition k node core p) (cfg : Config) :
    StrictMode.atPath cfg.strict node (k.path k.codeIndex) = some (p.inner cfg k).strict := by
  change _ = some (hasUseStrictDirective (p.code k) || cfg.strict)
  rw [Bool.or_comm]
  cases d <;> rename_i nesting shape <;> cases shape <;> first | contradiction | skip
  all_goals cases cfg.strict <;> first | rfl | apply mode

theorem Definition.parameter_mode (d : Definition k node core p) (cfg : Config)
    (existsParam : k ≠ .getter) :
    StrictMode.atPath cfg.strict node (k.path k.paramsIndex) = some (p.inner cfg k).strict := by
  change _ = some (hasUseStrictDirective (p.code k) || cfg.strict)
  rw [Bool.or_comm]
  cases d <;> rename_i nesting shape <;> cases shape <;> first | contradiction | skip
  all_goals cases cfg.strict <;> first | rfl | apply mode

theorem Definition.tail (d : Definition k node core p) (cfg : Config) :
    Tail.functionRoot (p.inner cfg k).strict (p.code k) =
      ((p.inner cfg k).strict && !k.nested) := by
  generalize (p.inner cfg k).strict = s
  cases d <;> rename_i nesting shape <;> cases shape <;>
    first | contradiction | (cases s <;> rfl)

end Ecma262.Runtime.MethodDefinitionAudit

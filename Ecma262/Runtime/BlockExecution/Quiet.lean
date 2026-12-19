module

public import Ecma262.Runtime.Async
public import Ecma262.Runtime.Statement

@[expose] public section

namespace Ecma262.Runtime.BlockExecution

/-- The closure of empty statements under sequencing and declaration-free
blocks, using the same await operation as the source translator. -/
inductive Quiet (r : Realm) : Statement → Prop
  | empty : Quiet r emptyStatement
  | seq (items : List Statement) (all : ∀ x ∈ items, Quiet r x) : Quiet r (sequence items)
  | block (items : List Statement) (all : ∀ x ∈ items, Quiet r x) :
      Quiet r (blockStatement r [] items false (some (await r)))

end Ecma262.Runtime.BlockExecution

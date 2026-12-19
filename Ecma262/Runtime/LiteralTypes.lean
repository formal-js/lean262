module

public import Ecma262.Runtime.Expression

@[expose] public section

namespace Ecma262.Runtime

/-- Computed names keep their evaluation suspended until the property
is reached. Even a constant computed name never denotes a proto setter. -/
structure LiteralName where
  computed : Bool
  eval : Program Key

inductive LiteralElement where
  | elision (width : Nat)
  | single (expr : Evaluation)
  | spread (expr : Evaluation)

abbrev OversizedName := {us : Units // 2^53 ≤ us.length}

inductive LiteralDefinition where
  | shorthand (name : JSString) (expr : Evaluation)
  | oversizedShorthand (name : OversizedName)
  | pair (name : LiteralName) (expr : Evaluation)
      (named : Option ((Key ⊕ PrivateName) → Program Value))
  | spread (expr : Evaluation)
  | method (define : ObjectId → Program Unit)

end Ecma262.Runtime

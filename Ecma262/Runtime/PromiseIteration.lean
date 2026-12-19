module

public import Ecma262.Runtime.PromiseIteration.Any
public import Ecma262.Runtime.PromiseIteration.Closing

@[expose] public section

/-!
The four Promise combinators, from installed property lookup and call
to iterator consumption and abrupt settlement. The result closures and
their shared records are specified in PromiseElements.
-/

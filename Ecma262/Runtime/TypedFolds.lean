module

public import Ecma262.Runtime.TypedFolds.Validation
public import Ecma262.Runtime.TypedFolds.Staging

@[expose] public section

/-!
Typed-array FindViaPredicate and reductions. The installed-method
equivalence is TypedFolds.installed. TypedFolds.trial_get connects each
safe, ordinary typed-array read to the same operation used by reduction.
The Resize theorems exercise both paths against a real bound callback.
-/

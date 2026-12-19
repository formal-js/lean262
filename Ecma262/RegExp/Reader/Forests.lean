module

public import Ecma262.RegExp.Reader.Widen
public import Ecma262.Grammar.Chart.AllParses

@[expose] public section

namespace Ecma262.RegExp.Reader.Forests

-- The same derivation coverage also serves the syntactic grammar,
-- where supplemental parsing can distinguish trees at one endpoint.
export Grammar.Chart.AllParses (All enumerate)

end Ecma262.RegExp.Reader.Forests

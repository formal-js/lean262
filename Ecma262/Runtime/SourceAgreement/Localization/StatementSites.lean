module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Item
public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Overlap

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites
open Grammar

/-- Both wrappers pass the inherited Yield and Await bits. Thus the
expression-statement and lexical-declaration exclusions apply together. -/
theorem item : Stable .StatementListItem := itemOf noOverlap

theorem itemSafe (c : Config) (n m d : Nat) :
    Residual.Safe c n m d .StatementListItem := itemSafeOf noOverlap c n m d

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites

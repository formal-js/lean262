import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Item
import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export
import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Prefix

namespace Ecma262.Checks.ModuleSites
open Grammar Runtime.SourceAgreement.Localization Residual

example (c : Config) : Safe c 2 2 2 .ModuleItem := ModuleSites.moduleItem c
example (c : Config) : Safe c 2 2 2 .ExportDeclaration := ModuleSites.exportDeclaration c

/-- Any two actual alternatives selected for the same token span
agree on the call targets and the width of every immediate child. -/
example (site : nt = NT.ExportDeclaration ∨ nt = NT.ModuleItem)
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  rcases site with rfl|rfl
  · exact equal_layout (ModuleSites.exportDeclaration c) rfl p q
  · exact equal_layout (ModuleSites.moduleItem c) rfl p q

example : Statements.PrefixUnique .ImportDeclaration := ModuleSites.importPrefix

example (fn : Statements.PrefixUnique .HoistableDeclaration)
    (cl : Statements.PrefixUnique .ClassDeclaration) :
    Statements.PrefixUnique .ExportDeclaration := ModuleSites.exportPrefix fn cl

example (stmt : Statements.PrefixUnique .StatementListItem)
    (fn : Statements.PrefixUnique .HoistableDeclaration)
    (cl : Statements.PrefixUnique .ClassDeclaration) :
    Statements.PrefixUnique .ModuleItem := ModuleSites.modulePrefix stmt fn cl

end Ecma262.Checks.ModuleSites

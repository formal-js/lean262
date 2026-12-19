module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites
public import Ecma262.Runtime.SourceAgreement.Internal.Reader
public import Ecma262.Runtime.SourceAgreement.Internal.Inspect
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Prefix
public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites
public import Ecma262.Runtime.SourceAgreement.Localization.ClassElements
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Block
public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Item
public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export
public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Prefix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar SourceCode Localization

private theorem stable {nt : NT} (syn : LexicalAudit.syntactic nt = true)
    (safe : ∀ c, Residual.Safe c 2 2 2 nt) : Statements.Stable nt :=
  fun p q => Residual.equal_layout (safe _) syn p q

/-- Complete the finite classification of immediate child layouts.
All the judgments here are quantified over arbitrary right contexts. -/
theorem fixed : Internal.Fixed := by
  intro nt mem
  simp only [Operators.Select.remaining,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Statements.Dispatch.stable
  · exact Statements.statementList
  · exact Statements.Sites.item
  · exact ForSites.awaitStable
  · exact Statements.ifStable
  · exact Statements.Sites.iteration
  · exact ForSites.classicStable
  · exact ForSites.forInOfStable
  · exact Statements.Switch.caseBlock
  · exact Statements.Switch.caseClauses
  · exact Statements.caseClause
  · exact ClassElements.stable
  · exact Statements.moduleList
  · exact (stable (nt := .ModuleItem) rfl ModuleSites.moduleItem)
  · exact (stable (nt := .ExportDeclaration) rfl ModuleSites.exportDeclaration)

/-- Two complete parses of the same source, including independent
lexing, ASI, cover reparsing and span restoration, have identical
trees. The external native-function display grammars are excluded. -/
theorem unique_internal (syn : LexicalAudit.syntactic goal)
    (ordinary : Reachable.external goal = false)
    (a : ASI.RefinedText c goal args src x) (b : ASI.RefinedText c goal args src y) :
    x = y := Internal.unique fixed syn ordinary a b

theorem unique_source (p : Parsed entry f src x) (q : Parsed entry f src y) :
    x = y := Internal.tree fixed p q

theorem unambiguous_source (entry : Entry) (f : Features) (src : Source) :
    ¬ Ambiguous entry f src := by
  rintro ⟨_,_,p,q,bad⟩
  exact bad (congrArg shape (unique_source p q))

theorem agreement (entry : Entry) (f : Features) (src : Source) :
    SourceRejection.Agreement entry f src := Internal.agreement fixed entry f src

end Ecma262.Runtime.SourceAgreement

module

public import Ecma262.Runtime.StatementAudit.SwitchCore.Grammar
public import Ecma262.Runtime.StatementAudit.BlocksDeclarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage.Script (Supply)

variable {r : Realm} {opts : Options} {cfg : Config} {n y : Node} {s : Site} {pos : List Nat}

private theorem declaration (d : Blocks.NamedPart r opts cfg y s)
    (clear : StatementErrors.containsUsing y = false) : Part r opts cfg y s := by
  obtain ⟨body,done,names,_,continueFlag,usingFlag⟩ := d
  exact ⟨body,done,names,continueFlag,usingFlag.trans clear.symm⟩

theorem variablePart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .VariableStatement)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (clear : StatementErrors.containsUsing y = false) :
    Part r opts (config r (base r) n) y s :=
  declaration (Blocks.variablePart ok clean p sym found same origin) clear

theorem lexicalPart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .LexicalDeclaration)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (clear : StatementErrors.containsUsing y = false)
    (item : ∃ a τ b υ, y = .production .StatementListItem a τ [.production .Declaration b υ [s.tree]]) :
    Part r opts (config r (base r) n) y s := by
  have no : StatementErrors.containsUsing s.tree = false := by
    obtain ⟨_,_,_,_,rfl⟩ := item
    change ((StatementErrors.containsUsing s.tree || false) || false) = false at clear
    simpa using clear
  exact declaration (Blocks.lexicalPart ok clean p sym found same origin no item) clear

end Ecma262.Runtime.StatementAudit.Switch

module

public import Ecma262.Runtime.StatementAudit.Hoistable.Returns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable.Returns
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage (valid_script)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {path : List Nat}
    {src : Source} {start : List Nat}

/-- An arbitrary chain of labelled statements may end in an ordinary
function declaration where Annex B permits it. -/
def simpleLabel : Node → Bool
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [fn@(.production .FunctionDeclaration ..)]] => simpleTree fn
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [.production .Statement _ _ [inner]]] => simpleLabel inner
  | _ => false

theorem includes_labels (plain : Labelled.Plain x) : simpleLabel x = true := by
  induction plain with
  | function layout fn => cases layout; exact includes_plain fn
  | more layout _ ih => cases layout; exact ih

private theorem label_tag (test : simpleLabel x = true) : x.symbol = some .LabelledStatement := by
  rw [simpleLabel.eq_def] at test
  split at test <;> first | contradiction | rfl

private theorem downstream (test : simpleLabel x = true)
    (chain : Labelled.Route x start y path) : simpleLabel y = true := by
  induction chain with
  | first => exact test
  | next _ layout _ ih => cases layout;exact ih

theorem labelled_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : simpleLabel s.tree = true) : Labelled.Ready r opts n y s k := by
  intro x path chain kind idNode body layout named visit _
  have here := downstream test chain
  cases kind with
  | declaration =>
    obtain ⟨_,_,_,rfl,origin,_⟩ := named
    apply operands (k := .FunctionDeclaration)
      ⟨Bindings.retained origin,valid_script ok visit.found visit.inherited⟩
    cases layout
    exact here
  | statement =>
    rintro ⟨_,_,nt,us,σ,xs,rfl,diff⟩
    cases layout
    change simpleLabel (.production nt us σ xs) = true at here
    exact False.elim (diff (Option.some.inj (label_tag here)))

theorem labelled_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .LabelledStatement) (test : simpleLabel s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  Labelled.local_of_ready ok req kind (labelled_ready ok test)

end Ecma262.Runtime.StatementAudit.Hoistable.Returns

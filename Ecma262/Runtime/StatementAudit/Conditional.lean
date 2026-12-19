module

public import Ecma262.Runtime.StatementAudit.Conditional.Assembly
public import Ecma262.Runtime.StatementAudit.Hoistable

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {n y : Node} {s : Site} {k : NT}

/-- Ordinary arms are translated at their own source paths and must
account for the var declarations and free jumps of those statements. -/
def OrdinaryReady (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop :=
  ∀ i, i = 4 ∨ i = 6 → ∀ ts ρ xs, Visit r n s i (.production .Statement ts ρ xs) →
    StatementReady r opts (config r (base r) n) (.production .Statement ts ρ xs) (i::s.path)

/-- Only the parameter operands and body of each actual legacy declaration
remain to translate. The mode, naming and local checks follow from acceptance. -/
def FunctionReady (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop :=
  ∀ i, i = 4 ∨ i = 6 → ∀ ts ρ xs, Visit r n s i (.production .FunctionDeclaration ts ρ xs) →
    ρ .Default = false → Permitted (config r (base r) n) →
    ∀ name, boundNames (.production .FunctionDeclaration ts ρ xs) = .ok [name] →
      Hoistable.Children r opts n (i::s.path) (.production .FunctionDeclaration ts ρ xs)

structure Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) : Prop where
  test : TestReady r opts n s
  ordinary : OrdinaryReady r opts n s
  functions : FunctionReady r opts n s

theorem branches (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Target r n s) (ready : Ready r opts n y s .IfStatement) :
    Branches r opts n s := by
  intro i index x arm v
  cases arm with
  | statement => exact ordinary (ready.ordinary i index _ _ _ v)
  | function named noReturn =>
    have mem := List.mem_of_getElem? v.child
    have allowed := legacy ok req mem rfl
    obtain ⟨name,bound⟩ := (syntheticBlocks_names s.tree).mp (synthetic ok req) _ mem rfl
    have child := ready.functions i index _ _ _ v named allowed name bound
    have origin := v.original.origin noReturn (by decide)
    obtain ⟨part,done,_,⟨_,vars⟩,br,ct,_⟩ := Hoistable.compile_of_ready ok origin named
      bound v.inherited v.found child false
    exact ⟨_,_,synthetic_arm named noReturn allowed done vars br ct⟩

/-- Both ordinary productions and all four web-legacy productions,
with the real child order and synthetic block boundaries. -/
theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .IfStatement) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  subst k
  exact local_of_result req (assemble ok (target req) ready.test (branches ok (target req) ready))

end Ecma262.Runtime.StatementAudit.Conditional

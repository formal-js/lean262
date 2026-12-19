module

public import Ecma262.Runtime.ExpressionCoverage.Core
public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Region
open Grammar SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {entry : Entry} {features : Features} {src : Source} {root x y : Node}

def excluded := NT.MethodDefinition :: NT.ClassStaticBlock :: functions

def clean (x : Node) := !excluded.any x.contains

theorem clean_iff : clean x = true ↔ ∀ k ∈ excluded, x.contains k = false := by
  simp [clean,List.any_eq_false]

theorem down (test : clean x = true) (loc : Within x y) : clean y = true :=
  clean_iff.mpr fun k m => loc.excludes (clean_iff.mp test k m)

/-- All nested class tails have been statically checked by the enclosing
source unit. Re-enter induction in strict mode for bases, field names and
field initializers, even if the source unit is a sloppy script. -/
theorem solved {x : Node} (ok : CheckedTree entry features src root)
    (loc : Within root x) (test : clean x = true) (ctx : Context) : Solved ctx x := by
  have sub (c : Context) : Smaller c x :=
    fun _ pos => solved ok (loc.trans pos.position) (down test pos.position) c
  have absent := clean_iff.mp test
  have methods := absent .MethodDefinition (by decide)
  refine step (sub ctx) (components (sub ctx) ((sub ctx).object methods)
    (fun p => Fields.typed p ok loc (sub _) methods (absent _ (by decide))) ?_)
  intro k m p
  exact (Bool.false_ne_true ((absent k (.tail _ (.tail _ m))).symm.trans
    ((Within.self x).contains p.tag))).elim
termination_by sizeOf x
decreasing_by exact pos.smaller

theorem smaller (ok : CheckedTree entry features src root) (loc : Within root x)
    (test : clean x = true) (ctx : Context) : Smaller ctx x :=
  fun _ pos => solved ok (loc.trans pos.position) (down test pos.position) ctx

end Ecma262.Runtime.ExpressionCoverage.Classes.Region

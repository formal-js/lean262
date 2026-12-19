module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Checks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
open Grammar
variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {ctx : Context} {root x : Node}

private theorem ordinary (licensed : Checked ctx root) (pos : Within root x)
    (off : enabled ctx = false) (yes : simple dup x = true) : catchTest dup x = true := by
  unfold simple at yes
  split at yes
  · have guard := licensed pos
    unfold enabled at off
    rw [off] at guard
    simp only [catchTest,guard,Bool.and_true,Bool.true_and,(Bool.and_eq_true_iff.mp yes).1]
  · contradiction

/-- For a host without the optional catch exemption every accepted
statement matching the extended test satisfies the original test. -/
theorem disabled (licensed : Checked ctx root) (pos : Within root x)
    (off : enabled ctx = false) : testWith dup x = Exceptions.testWith dup x := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun yes => ?_,old⟩
  rcases Bool.or_eq_true_iff.mp yes with normal|more
  · exact normal
  unfold extra at more
  split at more
  · obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp more
    exact Bool.and_eq_true_iff.mpr ⟨b,ordinary licensed
      ((pos.child (.head _)).position.child (.tail _ (.tail _ (.head _)))).position off c⟩
  · obtain ⟨bc,f⟩ := Bool.and_eq_true_iff.mp more
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp bc
    simp only [Exceptions.testWith]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨b,ordinary licensed
      ((pos.child (.head _)).position.child (.tail _ (.tail _ (.head _)))).position off c⟩,f⟩
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex

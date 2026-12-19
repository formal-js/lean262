module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteShape

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Context} {x x' y : Node} {e : Env} {ts us : Grammar.Stream}

theorem branch_shape {s} (a : Represents k x s) :
    shape k.annex (branch ts e x y) =
      ((describe (branch ts e x y) k.annex y [0,2]).map Subtype.val).map (Shape.either s) := by
  let z := branch ts e x y
  obtain ⟨w,left,eq⟩ := Option.map_eq_some_iff.mp (a.meaning z [0,0])
  change (describe z k.annex _ []).map Subtype.val = _
  rw [branch,describe,describe]
  change describe z k.annex x ([] ++ [0] ++ [0]) = some w at left
  rw [left]
  change _ = ((describe z k.annex y ([] ++ [0] ++ [2])).map Subtype.val).map _
  rw [← eq]
  cases describe z k.annex y ([] ++ [0] ++ [2]) <;> rfl

theorem Rewrite.shape_eq (h : Rewrite k x x') :
    shape k.annex (branch ts e x y) = shape k.annex (branch us e x' y) := by
  obtain ⟨s,a,b⟩ := h.same
  rw [branch_shape a,branch_shape b]
  exact congrArg (Option.map (Shape.either s)) (h.suffix_shape y [])

theorem Rewrite.aligned {slots : Slots} (h : Rewrite k x x')
    (root : slots.pattern = branch ts e x y) (host : slots.annexB = k.annex)
    (full : (shape slots.annexB slots.pattern).isSome) :
    Aligned slots (branch us e x' y) := by
  apply Or.inr;apply Or.inr
  rw [root,counted h.old,counted h.new,host]
  rw [root,host] at full
  exact ⟨rfl,h.names,.inl ⟨full,h.shape_eq⟩⟩

end Ecma262.RegExp.Reader.UnicodeRewrite

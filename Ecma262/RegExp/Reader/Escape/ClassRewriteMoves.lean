module

public import Ecma262.RegExp.Reader.Escape.LeafTotal

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail
open UnicodeDisplay EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Track the flat lexical scanner across a sequence of substitutions.
Raw slashes are only changed outside a class. A line break can be
changed in either state, always after a completed escape. -/
inductive Moves : State → Grammar.Stream → Grammar.Stream → State → Prop
  | keep {s xs t} (ok : Valid s (spelling xs) t) : Moves s xs xs t
  | next {s pre p b xs ys t} (head : Valid s (spelling pre) (state b))
      (h : trigger p) (inside : b = true → p.val ≠ 47)
      (tail : Moves (state b) xs ys t) :
      Moves s (pre ++ (input [p] ++ xs)) (pre ++ (input (chunk p) ++ ys)) t

variable {xs ys ts us : Grammar.Stream} {s t u : State} {p : CodePoint} {b : Bool}

theorem Moves.nil (s : State) : Moves s [] [] s := .keep ⟨rfl,rfl⟩

theorem Moves.prefix (head : Valid s (spelling ts) t) (tail : Moves t xs ys u) :
    Moves s (ts ++ xs) (ts ++ ys) u := by
  cases tail with
  | keep ok =>
    apply keep
    rw [Leaf.sp];exact head.append ok
  | @next _ pre p b _ _ _ valid h inside more =>
    have joined : Valid s (spelling (ts ++ pre)) (state b) := by
      rw [Leaf.sp];exact head.append valid
    simpa only [List.append_assoc] using next joined h inside more

theorem Moves.join (left : Moves s xs ys t) (right : Moves t ts us u) :
    Moves s (xs ++ ts) (ys ++ us) u := by
  induction left with
  | keep ok => exact Moves.prefix ok right
  | next valid h inside _ ih =>
    simpa only [List.append_assoc] using next valid h inside (ih right)

theorem Moves.change (h : trigger p) (inside : b = true → p.val ≠ 47) :
    Moves (state b) (input [p]) (input (chunk p)) (state b) := by
  simpa only [List.nil_append,List.append_nil] using
    next (s := state b) (pre := []) ⟨rfl,rfl⟩ h inside (nil (state b))

theorem Moves.outer (plan : Plan ts us) : Moves .outside ts us .outside := by
  induction plan with
  | keep valid => exact keep valid
  | next valid h _ ih => exact next (b := false) valid h (by intro h;contradiction) ih

theorem Moves.delta (h : Moves s xs ys t) (tail : Delta ts us) : Delta (xs ++ ts) (ys ++ us) := by
  cases h with
  | keep => exact tail.left _
  | @next _ pre p _ x y _ _ ok _ _ =>
    simpa only [List.append_assoc] using Delta.change pre ok (x ++ ts) (y ++ us)

theorem Moves.valid (h : Moves s xs ys t) : Valid s (spelling ys) t := by
  induction h with
  | keep ok => exact ok
  | @next _ pre p b _ _ _ head ok _ _ ih =>
    rw [Leaf.sp,Leaf.sp]
    apply head.append
    refine Valid.append ?_ ih
    rcases triggered ok with rfl|rfl|rfl|rfl|rfl <;> cases b <;> exact ⟨rfl,rfl⟩

theorem Moves.nonempty (h : Moves s xs ys t) (ne : Inverse.pts xs ≠ []) :
    Inverse.pts ys ≠ [] := by
  cases h with
  | keep => exact ne
  | @next _ pre p _ x y _ _ ok _ _ =>
    simp only [Inverse.pts,List.flatMap_append]
    rw [show (input (chunk p)).flatMap Token.text = chunk p from Inverse.pts_input _]
    unfold chunk;split <;> simp

end Ecma262.RegExp.Reader.ClassRewrite

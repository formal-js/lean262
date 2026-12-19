module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Left

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Chains

/-- The lexical state at depth zero. In `x.function * y`, the name
completes an operand. In `function* f(){}`, the star belongs to the
generator expression. Similarly, an initial sign can be unary. -/
inductive Mode
  | need | complete | property | generator
  deriving DecidableEq, Repr

def identify (w : Word) : Categories.Kind :=
  if w = [46] ∨ w = [47] ∨ w = [47,61] then .exact w else kind w

def wordAction (awaited : Bool) (mode : Mode) : Word → Mode × Nat
  | [46] | [63,46] => (.property,5)
  | [102,117,110,99,116,105,111,110] => (.generator,5)
  | [42] => if mode = .generator then (.complete,5) else (.need,4)
  | [47] | [37] => (.need,4)
  | [43] | [45] => (.need,if mode = .complete then 3 else 5)
  | [60,60] | [62,62] | [62,62,62] => (.need,2)
  | [60] | [62] | [60,61] | [62,61] | [105,110] | [105,110,115,116,97,110,99,101,111,102] => (.need,1)
  | [43,43] | [45,45] => (if mode = .complete then .complete else .need,5)
  | [97,119,97,105,116] => (if awaited && mode == .need then .need else .complete,5)
  | [100,101,108,101,116,101] | [118,111,105,100] | [116,121,112,101,111,102]
  | [126] | [33] | [42,42] | [110,101,119] | [101,120,116,101,110,100,115]
  | [61,61] | [61,61,61] | [33,61] | [33,61,61] | [124] | [124,124]
  | [38] | [38,38] | [94] | [63,63] => (.need,5)
  | [61] | [61,62] | [63] | [42,61] | [47,61] | [37,61] | [43,61] | [45,61]
  | [60,60,61] | [62,62,61] | [62,62,62,61] | [38,61] | [94,61] | [124,61]
  | [42,42,61] | [38,38,61] | [124,124,61] | [63,63,61] => (.need,0)
  | _ => (.complete,5)

def action (awaited : Bool) (mode : Mode) (label : Categories.Kind) :=
  if mode = .property then (Mode.complete,5) else
  match label with
  | .exact w => wordAction awaited mode w
  | _ => (.complete,5)

structure Cursor where
  level : Int
  mode : Mode
  pos : Nat
  last : Nat → Option Nat

def initial : Cursor := ⟨0,.need,0,fun _ => none⟩

def advance (w : Bool) (s : Cursor) (t : Token) : Cursor :=
  let a := action w s.mode (identify (spellingOf t))
  ⟨s.level + (stamp t).1,if s.level = 0 then a.1 else s.mode,s.pos + 1,
   fun k => if s.level = 0 ∧ a.2 < k then some s.pos else s.last k⟩

def scan (w : Bool) (s : Cursor) (ts : Stream) := ts.foldl (advance w) s

theorem append (w : Bool) (s : Cursor) (xs ys : Stream) :
    scan w s (xs ++ ys) = scan w (scan w s xs) ys := List.foldl_append

theorem next (w : Bool) (s : Cursor) (t : Token) (ts : Stream) :
    scan w s (t :: ts) = scan w (advance w s t) ts := rfl

theorem length (w : Bool) (s : Cursor) (ts : Stream) :
    (scan w s ts).pos = s.pos + ts.length := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [next,ih,List.length_cons]
    change s.pos + 1 + ts.length = _
    omega

theorem level (w : Bool) (s : Cursor) (ts : Stream) :
    (scan w s ts).level = s.level + depth ts := by
  induction ts generalizing s with
  | nil => simp [scan,depth]
  | cons t ts ih =>
    rw [next,ih,cons]
    exact Int.add_assoc _ _ _

structure Holds (k : Nat) (s v : Cursor) (endMode : Mode) : Prop where
  finalMode : v.mode = endMode
  stable : ∀ n ≤ k, v.last n = s.last n

theorem Holds.trans (a : Holds k s v m) (b : Holds k v u r) : Holds k s u r :=
  ⟨b.finalMode,fun n h => (b.stable n h).trans (a.stable n h)⟩

theorem Holds.reduce (a : Holds k s v m) (h : j ≤ k) : Holds j s v m :=
  ⟨a.finalMode,fun n i => a.stable n (Nat.le_trans i h)⟩

theorem hidden (w : Bool) (above : 0 < s.level) (inside : Enclosure.Nonnegative ts) :
    Holds k s (scan w s ts) s.mode := by
  have walk (q : Cursor) (ys : Stream)
      (h : ∀ a t b, ys = a ++ t :: b → 0 < q.level + depth a) :
      Holds k q (scan w q ys) q.mode := by
    induction ys generalizing q with
    | nil => exact ⟨rfl,by intros;rfl⟩
    | cons t ys ih =>
      have nonzero : q.level ≠ 0 := by
        have hit := h [] t ys rfl
        change 0 < q.level + 0 at hit
        omega
      have step : Holds k q (advance w q t) q.mode := by
        exact ⟨by simp [advance,nonzero],by intros;simp [advance,nonzero]⟩
      have rest := ih (advance w q t) (by
        intro a u b e
        have hit := h (t :: a) u b (by rw [e];rfl)
        rw [cons,←Int.add_assoc] at hit
        exact hit)
      rw [step.finalMode] at rest
      exact step.trans rest
  apply walk
  intro a t b e
  have check := inside a t b e
  omega

end Ecma262.Runtime.SourceAgreement.Localization.Operators
